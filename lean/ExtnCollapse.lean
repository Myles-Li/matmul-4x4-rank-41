import ExtnQuiet

/-! # Vanishing physical part at a single operator with nonzero active coefficient -/

noncomputable section
namespace Rank41.Extn
open Module Matrix Rank41.Incidence Radial Motion Pencil Filter
variable {n : ℕ} (r : Radial n)

variable {r} {b : V}
namespace Single

theorem rank_one (s : Single r) (g : r.Covered) (a : ¬ s.Quiet b) :
    ∃ l : V, ∃ C : Mat4, ∀ x : V, s.T₀ x = (x ⬝ᵥ l) • C := by
  unfold Quiet silent at a
  push Not at a
  obtain ⟨B,hB,t,e⟩ := a
  let k := (s.β b).comp (r.shot b B)
  have nz : k ≠ 0 := fun z => e (LinearMap.congr_fun z t)
  obtain ⟨C,h⟩ := (s.tied g hB).outer nz
  let f := LinearMap.inl ℂ V (ℂ × ℂ)
  obtain ⟨l,p⟩ := dot_form (k.comp f)
  exact ⟨l,C,fun x => (h (f x)).trans (by rw [← p]; rfl)⟩

theorem collapse (s : Single r) (g : r.Covered) (p : r.Normal b) (a : s.Open b)
    (f : s.Flows b) (d : finrank ℂ r.simult = 14) (l : 2 ≤ finrank ℂ (r.onPlane b))
    {M : Wave} (z : M ∈ s.equations b) :
    ∀ B ∈ r.onPlane b, ∀ t c, s.σ c (r.shot b B (M t)) = 0 := by
  obtain ⟨v,C,h⟩ := s.rank_one g (s.active g p a f d l)
  have eq (B) (m : B ∈ r.onPlane b) (t c) :
      s.σ c (r.shot b B (M t)) + s.β c (r.shot b B (M v)) • vecMul t C = 0 := by
    have k := z.2 _ m c t
    rw [h,s.mark_dot,vecMul_smul] at k
    exact k
  by_cases u : C = 0
  · subst C
    intro B m t c
    simpa using eq B m t c
  have off (B) (m : B ∈ r.onPlane b) :
      s.β b (r.shot b B (M v)) = 0 := by
    by_contra ne
    apply u
    apply Matrix.vecMul_injective
    funext x
    change vecMul x C = vecMul x 0
    have t := eq B m x b
    rw [s.no_row g m,zero_add] at t
    rw [vecMul_zero]
    exact (smul_eq_zero.mp t).resolve_left ne
  obtain ⟨c,k,y⟩ := s.proportional d a
  let : AddCommGroup (r.onPlane b) := Module.addCommMonoidToAddCommGroup ℂ
  let F : r.onPlane b →ₗ[ℂ] ℂ := ((s.β c).comp (r.fan b (M v))).domRestrict (r.onPlane b)
  have ne : LinearMap.ker F ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    rw [finrank_self]
    exact l
  obtain ⟨⟨B,m⟩,hc,nB⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
  have hb : B ≠ 0 := fun e => nB (Subtype.ext e)
  have m' : r.shot b B (M v) ∈ r.simult := r.shot_simult g m ⟨_,rfl⟩
  have zero (u) : s.β u (r.shot b B (M v)) = 0 := by
    rw [y _ _ ⟨m',off _ m⟩,show s.β c (r.shot b B (M v)) = 0 from hc,smul_zero]
  have w : r.shot b B (M v) = 0 := by
    apply s.separate g m' zero
    intro u
    simpa only [zero,zero_smul,add_zero] using eq B m v u
  have t : M v = 0 :=
    r.faithful p (r.pair_le B.property) (fun e => hb (Subtype.ext e)) w
  intro A ha x u
  simpa only [t,map_zero,zero_smul,add_zero] using eq A ha x u

def hidden (s : Single r) := r.simult ⊓ ⨅ c, LinearMap.ker (s.σ c)

theorem hidden_dim (s : Single r) (g : r.Covered) (d : finrank ℂ r.simult = 14) :
    finrank ℂ s.hidden ≤ 2 := by
  have sub : r.realWords ⊔ s.hidden ≤ r.simult := sup_le r.real_sub inf_le_left
  have eq : r.realWords ⊓ s.hidden = ⊥ := by
    apply eq_bot_iff.mpr
    intro w h
    have m : w ∈ ⨅ c, LinearMap.ker (s.σ c) := h.2.2
    simp only [Submodule.mem_iInf,LinearMap.mem_ker] at m
    exact s.separate g h.2.1 (fun c => s.off c _ h.1) m
  have t := Submodule.finrank_sup_add_finrank_inf_eq r.realWords s.hidden
  rw [eq,finrank_bot,add_zero,r.dim_real] at t
  have x := Submodule.finrank_mono sub
  omega

theorem hide (s : Single r) (g : r.Covered) (p : r.Normal b) (a : s.Open b)
    (f : s.Flows b) (d : finrank ℂ r.simult = 14) (l : 2 ≤ finrank ℂ (r.onPlane b)) :
    ∃ E : firstDomain r, E ≠ 0 ∧ ∀ B ∈ r.onPlane b, product r E B ∈ s.hidden := by
  obtain ⟨M,z,nM⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (s.equations_rank g p a f d l).1
  obtain ⟨t,nt⟩ : ∃ t, M t ≠ 0 := by by_contra! no; exact nM (LinearMap.ext no)
  have pm : r.panel b (M t) ∈ firstDomain r := by
    constructor
    · change r.A (r.panel b (M t)) = 0
      rw [panel_apply,surface_apply,map_add,map_add,map_smul,map_smul,r.adjust_A,
        show r.A r.X = 0 from r.g.ax,show r.A r.P = 0 from r.pure.ap]
      simp
    · change r.N (r.panel b (M t)) = 0
      rw [panel_apply,surface_apply,map_add,map_add,map_smul,map_smul,r.adjust_N,
        show r.N r.X = 0 from r.g.nx,show r.N r.P = 0 from r.pure.np]
      simp
  refine ⟨⟨_,pm⟩,fun e => nt (r.panel_inj p.1 ?_),?_⟩
  · rw [map_zero]
    exact congrArg Subtype.val e
  intro B m
  refine ⟨r.shot_simult g m ⟨M t,rfl⟩,?_⟩
  change r.shot b B (M t) ∈ ⨅ c, LinearMap.ker (s.σ c)
  simp only [Submodule.mem_iInf,LinearMap.mem_ker]
  exact s.collapse g p a f d l z B m t

end Single
end Rank41.Extn

#print axioms Rank41.Extn.Single.hide
