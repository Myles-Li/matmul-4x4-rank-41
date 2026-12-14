import ExtnMatches

/-! # A silent multiplier plane is impossible for a moving kernel -/

noncomputable section
namespace Rank41.Extn
open Module Matrix Rank41.Incidence Radial Motion Pencil Filter
variable {n : ℕ} (r : Radial n)

variable {r} {b c : V} {B C : r.pairSpace}

namespace Single

def reducedSpace (s : Single r) (b : V) := r.simult ⊓ LinearMap.ker (s.β b)

def Proportional (s : Single r) (b c : V) (k : V → ℂ) := ∀ d, ∀ w ∈ s.reducedSpace b,
  s.β d w = k d • s.β c w

theorem proportional (s : Single r) (d : finrank ℂ r.simult = 14) (a : s.Open b) :
    ∃ c k, s.Proportional b c k := by
  obtain ⟨w,hw,n⟩ := a
  have wout : w ∉ s.reducedSpace b := fun h => n h.2
  let U := s.reducedSpace b
  have sm : finrank ℂ U ≤ 13 := by
    have h : U < r.simult := lt_of_le_of_ne inf_le_left (fun e => wout (e.ge hw))
    have t := Submodule.finrank_lt_finrank_of_lt h
    omega
  have sub : r.realWords ≤ U := fun w h => ⟨r.real_sub h,s.off _ _ h⟩
  by_cases eq : U = r.realWords
  · refine ⟨b,fun _ => 0,?_⟩
    intro d w h
    rw [s.off _ _ (eq.le h),zero_smul]
  obtain ⟨v,hv,nv⟩ := SetLike.exists_of_lt (lt_of_le_of_ne sub (Ne.symm eq))
  obtain ⟨c,nc⟩ := not_forall.mp (mt (s.span v hv.1) nv)
  have e : r.realWords ⊔ line v = U := by
    apply Submodule.eq_of_le_of_finrank_le
      (sup_le sub ((Submodule.span_singleton_le_iff_mem _ _).mpr hv))
    have t : r.realWords < r.realWords ⊔ line v := lt_of_le_of_ne le_sup_left
      (fun e => nv ((sup_eq_left.mp e.symm) (Submodule.mem_span_singleton_self _)))
    have t' := Submodule.finrank_lt_finrank_of_lt t
    rw [r.dim_real] at t'
    exact sm.trans t'
  refine ⟨c,fun d => s.β d v / s.β c v,?_⟩
  intro d w hw
  obtain ⟨x,hx,_,ht,rfl⟩ := Submodule.mem_sup.mp (e.ge hw)
  obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp ht
  rw [map_add,map_add,s.off _ _ hx,s.off _ _ hx,zero_add,zero_add,map_smul,map_smul,
    smul_comm (_ / _),smul_eq_mul (s.β d v / _),div_mul_cancel₀ _ nc]

variable {s : Single r} {k : V → ℂ}

def smallSpace (s : Single r) (b c : V) (k : V → ℂ) : Submodule ℂ (Words n) where
  carrier := {w | w ∈ s.reducedSpace b ∧ ∀ d, s.σ d w = k d • s.σ c w}
  zero_mem' := ⟨Submodule.zero_mem _,fun _ => by simp⟩
  add_mem' := by
    rintro _ _ ⟨p,q⟩ ⟨u,v⟩
    exact ⟨Submodule.add_mem _ p u,fun d => by rw [map_add,map_add,q,v,smul_add]⟩
  smul_mem' := by
    rintro t w ⟨p,q⟩
    exact ⟨Submodule.smul_mem _ t p,fun d => by rw [map_smul,map_smul,q,smul_comm]⟩

theorem Proportional.small (h : s.Proportional b c k) (g : r.Covered) :
    finrank ℂ (s.smallSpace b c k) ≤ 5 := by
  let L := ((s.σ c).prod (s.β c)).domRestrict (s.smallSpace b c k)
  have i : Function.Injective L := by
    apply (injective_iff_map_eq_zero L).mpr
    intro w e
    have a : s.σ c w.val = 0 := congrArg Prod.fst e
    have z : s.β c w.val = 0 := congrArg Prod.snd e
    exact Subtype.ext (s.separate g w.property.1.1 (fun d => by
      rw [h d _ w.property.1,z,smul_zero]) (fun d => by rw [w.property.2,a,smul_zero]))
  have d := LinearMap.finrank_le_finrank_of_injective i
  rwa [finrank_prod,dimV,finrank_self] at d

theorem Quiet.reduced (q : s.Quiet b) (g : r.Covered) (m : B ∈ r.onPlane b) (x : T) :
    r.shot b B x ∈ s.reducedSpace b := ⟨r.shot_simult g m ⟨x,rfl⟩,q _ m x⟩

theorem Proportional.marks (h : s.Proportional b c k) (g : r.Covered) (q : s.Quiet b)
    (m : B ∈ r.onPlane b) (M : Wave) (d : V) :
    s.mark b d B M = k d • s.mark b c B M := by
  apply sub_eq_zero.mp
  apply dot_tests
  intro a
  rw [dotProduct_comm,sub_dotProduct,smul_dotProduct,s.mark_dot,s.mark_dot,
    h d _ (q.reduced g m (M a)),sub_self]

theorem Proportional.support (h : s.Proportional b c k) (g : r.Covered) (q : s.Quiet b)
    (m : B ∈ r.onPlane b) {M : Wave} (z : M ∈ s.equations b) :
    LinearMap.range M ≤ (s.smallSpace b c k).comap (r.shot b B) := by
  rintro _ ⟨a,rfl⟩
  refine ⟨q.reduced g m (M a),fun d => ?_⟩
  change s.σ d (r.shot b B (M a)) = _
  have t := eq_neg_of_add_eq_zero_left (z.2 B m d a)
  rw [h.marks g q m M d,map_smul,vecMul_smul] at t
  rw [t,eq_neg_of_add_eq_zero_left (z.2 B m c a),smul_neg]

theorem Proportional.link (h : s.Proportional b c k) (g : r.Covered) (q : s.Quiet b)
    (m : B ∈ r.onPlane b) (n : C ∈ r.onPlane b)
    {M N : Wave} (z : M ∈ s.equations b) (w : N ∈ s.equations b)
    (e : s.mark b c B M = s.mark b c C N) (a : V) :
    r.shot b B (M a) = r.shot b C (N a) := by
  have f (d) : s.mark b d B M = s.mark b d C N := by
    rw [h.marks g q m M d,h.marks g q n N d,e]
  apply sub_eq_zero.mp
  apply s.separate g (r.simult.sub_mem (q.reduced g m _).1 (q.reduced g n _).1)
  · intro d
    rw [map_sub,← s.mark_dot,← s.mark_dot,f,sub_self]
  intro d
  rw [map_sub,eq_neg_of_add_eq_zero_left (z.2 _ m d a),
    eq_neg_of_add_eq_zero_left (w.2 _ n d a),f,sub_self]

theorem active (s : Single r) (g : r.Covered) (p : r.Normal b) (a : s.Open b)
    (f : s.Flows b) (d : finrank ℂ r.simult = 14) (l : 2 ≤ finrank ℂ (r.onPlane b)) :
    ¬ s.Quiet b := by
  intro q
  obtain ⟨c,k,h⟩ := s.proportional d a
  obtain ⟨B,m,nb,_⟩ := r.full_pattern _ (by omega : 1 ≤ finrank ℂ (r.onPlane b))
  obtain ⟨C,n,ne⟩ : ∃ C ∈ r.onPlane b, C ∉ line B := by
    by_contra! bad
    have t := (Submodule.finrank_mono (show r.onPlane b ≤ line B from fun _ u => bad _ u)).trans
      (line_le _)
    omega
  have pen := free_shot p nb ne
  let K := s.smallSpace b c k
  let D := K.comap (r.shot b B) ⊓ K.comap (r.shot b C)
  have size : finrank ℂ D ≤ 4 := by
    by_cases u : 0 < finrank ℂ D
    · have x := LinearPencil.growth pen (W := K) u (fun _ t => t.1) (fun _ t => t.2)
      exact Nat.le_of_lt_succ (lt_of_lt_of_le x (h.small g))
    omega
  apply five_space pen (s.equations b) ((s.equations_rank g p a f d l).2 q)
    (fun _ z => z.1) D size (fun _ z => le_inf (h.support g q m z) (h.support g q n z))
    (s.mark b c B) (s.mark b c C)
    (fun _ z => s.mark_mem B z.1 b c) (fun _ z => s.mark_mem C z.1 b c)
  exact fun _ z _ w e => h.link g q m n z w e

end Single
end Rank41.Extn

#print axioms Rank41.Extn.Single.active
