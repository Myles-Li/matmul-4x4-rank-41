import ExtnClear

/-! # Separation of two square roots with distinct leakage forms -/

noncomputable section
namespace Rank41.Extn
open Module Matrix Rank41.Incidence Radial Motion Pencil Filter
variable {n : ℕ} (r : Radial n)

structure Witness (r : Radial n) (b : V) where
  u : Words n
  s : SquareOf (pulse r b u)
  inj : Function.Injective (diagonal (reads r b) u)
  clear : Clear r b u

variable {r} {b : V}

theorem panel_unit (r : Radial n) (b : V) : r.panel b (radial 1 0) = r.X := by
  rw [panel_apply]
  change r.surface b 0 + ((1:ℂ) • r.X + (0:ℂ) • r.P) = r.X
  rw [map_zero,one_smul,zero_smul,add_zero,zero_add]

theorem narrow_mask (b : V) (I : Set (Fin n)) (l p : Form)
    (h : ∀ x, l x = 0 → p x = 0 → ∀ i ∈ I, reads r b i x = 0) :
    Narrow r b I := by
  let e := radial 1 0
  have sufficient (f : Form) (g : ∀ y, f y = 0 → ∃ c : ℂ, l (y-c • e) = 0 ∧ p (y-c • e) = 0) :
      Narrow r b I := by
    refine ⟨f,?_⟩
    rintro w ⟨m,k⟩ y hy
    obtain ⟨c,u,v⟩ := g y hy
    have z : r.scale (r.panel b (y-c • e)) w = 0 := by
      funext i
      rw [scale_apply,Pi.zero_apply]
      by_cases hi : i ∈ I
      · rw [show r.F.left i _ = 0 from h _ u v _ hi,zero_div,zero_mul]
      rw [k i hi,mul_zero]
    have t : r.readOut (r.panel b (y-c • e)) w = 0 := (congrArg (out r.F) z).trans (map_zero _)
    rw [map_sub,map_smul,show r.panel b e = r.X from panel_unit r b,map_sub,map_smul,
      LinearMap.sub_apply,LinearMap.smul_apply,r.read_X m.1,smul_zero,sub_zero] at t
    exact t
  by_cases a : l e = 0
  · by_cases d : p e = 0
    · refine ⟨0,?_⟩
      rintro w ⟨m,k⟩ y _
      have z : w = 0 := by
        funext i
        by_cases hi : i ∈ I
        · have t := h e a d i hi
          rw [reads_apply,show r.panel b e = r.X from panel_unit r b] at t
          exact ((r.memS _).mp m.1).2 _ ((mem_zeros _ _).mpr t)
        exact k _ hi
      rw [z,map_zero]; rfl
    refine sufficient l fun y hy => ⟨p y / p e,?_,?_⟩
    · rw [map_sub,map_smul,a,hy,smul_zero,sub_zero]
    rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ d,sub_self]
  refine sufficient (p - ((l e)⁻¹ * p e) • l) fun y hy => ⟨l y / l e,?_,?_⟩
  · rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ a,sub_self]
  rw [map_sub,map_smul,smul_eq_mul,sub_eq_zero]
  have eq := sub_eq_zero.mp (show p y - ((l e)⁻¹ * p e) * l y = 0 from hy)
  rw [eq]; ring

namespace Witness

variable (u v : Witness r b)

theorem thin (a : Good r b) {y} (h : u.s.l y = 0) :
    diagonal (reads r b) u.u y ∈ r.thin b :=
  energy_zero a (diag_active a.cov _ _ _) ((u.s.zero_iff _).mpr h)

theorem free (a : Good r b) (k : v.s.l ∉ line u.s.l) :
    LinearPencil.Free (diagonal (reads r b) u.u) (diagonal (reads r b) v.u) := by
  refine ⟨u.inj,v.inj,?_⟩
  intro t x e
  by_contra nx
  let I := {i | v.u i ≠ t * u.u i}
  let L := diagonal (reads r b)
  have narrow : Narrow r b I := by
    apply narrow_mask b I u.s.l v.s.l
    intro y h₁ h₂
    have z : L v.u y - t • L u.u y = 0 := by
      by_contra n
      apply nx
      exact physical_test a.cov a.normal ((r.thin b).sub_mem (v.thin a h₂)
        ((r.thin b).smul_mem t (u.thin a h₁))).1 n fun i => by
          have c : v.u i * reads r b i x = t * (u.u i * reads r b i x) := congrFun e i
          change _ * (v.u i * reads r b i y - t * (u.u i * reads r b i y)) = 0
          linear_combination (reads r b i y) * c
    intro i hi
    have c : (v.u i - t * u.u i) * reads r b i y = 0 := by
      rw [sub_mul,mul_assoc]
      exact congrFun z i
    exact (mul_eq_zero.mp c).resolve_left (sub_ne_zero.mpr hi)
  have ex : ∃ y, u.s.l y = 0 ∧ v.s.l y ≠ 0 := by
    by_contra! h
    apply k
    apply Submodule.mem_span_singleton.mpr
    refine ⟨v.s.l u.s.x,LinearMap.ext fun y => ?_⟩
    have m := h (y - u.s.l y • u.s.x) (by rw [map_sub,map_smul,u.s.unit,
      smul_eq_mul,mul_one,sub_self])
    rw [map_sub,map_smul,smul_eq_mul,mul_comm,sub_eq_zero] at m
    exact m.symm
  obtain ⟨y,hu,hv⟩ := ex
  let S := r.thin b ⊔ mask I
  have my : L v.u y ∈ S := by
    have h : L v.u y - t • L u.u y ∈ mask I := by
      intro i hi
      have z : v.u i = t * u.u i := not_ne_iff.mp hi
      change v.u i * reads r b i y - t * (u.u i * reads r b i y) = 0
      rw [z,mul_assoc,sub_self]
    have ht : t • L u.u y ∈ S := Submodule.mem_sup_left ((r.thin b).smul_mem _ (u.thin a hu))
    exact (S.sub_mem_iff_left ht).mp (Submodule.mem_sup_right h)
  apply v.clear I narrow
  rintro _ ⟨w,rfl⟩
  let c := v.s.l w / v.s.l y
  have h := v.thin a (y := w-c • y)
    (by rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ hv,sub_self])
  rw [map_sub,map_smul] at h
  exact (S.sub_mem_iff_left (S.smul_mem c my)).mp (Submodule.mem_sup_left h)

end Witness
end Rank41.Extn

#print axioms Rank41.Extn.Witness.free
