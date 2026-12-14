import SlcExtension
import InnerDuality
import NicePair

/-! # Choosing the fixed inner line, with all evaluations onto -/

noncomputable section
namespace Rank41.Slc
open Module Matrix Rank41.Incidence Motion Extn Radial Pencil Twv Restriction

variable {n : ℕ} (r : Radial n)

def spaceAt (p : V) := LinearMap.ker (r.A.prod (r.N.prod (atCol p)))

theorem space_mem {p : V} {M : Mat4} :
    M ∈ spaceAt r p ↔ OpenSlot r.F r.i r.j M ∧ M *ᵥ p = 0 := by
  rw [spaceAt,LinearMap.mem_ker]
  change (r.A M,r.N M,M *ᵥ p) = (0,0,0) ↔ (r.A M = 0 ∧ r.N M = 0) ∧ M *ᵥ p = 0
  rw [Prod.mk.injEq,Prod.mk.injEq,and_assoc]

theorem space_lower (p : V) : 10 ≤ finrank ℂ (spaceAt r p) := by
  have k := (r.A.prod (r.N.prod (atCol p))).finrank_range_add_finrank_ker
  have j := (LinearMap.range (r.A.prod (r.N.prod (atCol p)))).finrank_le
  rw [finrank_prod,finrank_prod,finrank_self,dimV] at j
  rw [dimM] at k
  unfold spaceAt
  omega

structure Point where
  p : perp r.y
  nonzero : p ≠ 0
  visible : ∀ s, p ∈ r.allBlind s → 3 ≤ finrank ℂ (r.allBlind s)
  onto : ∀ q, q ∉ ray p.val → Function.Surjective ((atCol q).domRestrict (spaceAt r p.val))

theorem detect_plane (A : LabelRead) (p q : V)
    (ne : ¬ rowSpace (entries A) ≤ ray p ⊔ ray q) :
    ∃ M : Mat4, M *ᵥ p = 0 ∧ M *ᵥ q = 0 ∧ A M ≠ 0 := by
  by_contra! bad
  apply ne
  intro w hw
  by_contra no
  obtain ⟨v,nv,z⟩ := separate_vec no
  apply nv
  apply (row_annihilator _ _).mp hw
  apply dot_tests
  intro u
  rw [← read_outer]
  apply bad
  · rw [outer_apply,dotProduct_comm v p,z _ (Submodule.mem_sup_left (in_ray _)),zero_smul]
  rw [outer_apply,dotProduct_comm v q,z _ (Submodule.mem_sup_right (in_ray _)),zero_smul]

theorem plane_adjust {A N : LabelRead} (hi : Nice A N)
    (s : Same A N r.A r.N) (p : V)
    (av : ∀ t : ℂ, (entries N - t • entries A).rank ≤ 2 →
      p ∉ rowSpace (entries N - t • entries A))
    (q : V) (nq : q ∉ ray p) :
    Function.Surjective ((atCol q).domRestrict (spaceAt r p)) := by
  have l : ¬rowSpace (entries A) ≤ ray p ⊔ ray q := by
    intro m
    have k := (Submodule.finrank_mono m).trans (dim_plane _ _)
    rw [dimRows] at k
    exact Nat.not_le_of_lt hi.high k
  have k (t : ℂ) : ¬rowSpace (entries (N - t • A)) ≤ ray p ⊔ ray q := by
    rw [map_sub,map_smul]
    intro m
    have d := (Submodule.finrank_mono m).trans (dim_plane _ _)
    rw [dimRows] at d
    have e := Submodule.eq_of_le_of_finrank_le m ((dim_plane _ _).trans
      (by rw [dimRows]; exact hi.diff t))
    exact av _ d (e.ge (Submodule.mem_sup_left (in_ray _)))
  obtain ⟨M,hp,hq,nm⟩ := detect_plane A p q l
  let t := N M / A M
  obtain ⟨W,wp,wq,nw⟩ := detect_plane _ p q (k t)
  obtain ⟨v,nv,z⟩ := separate_vec nq
  intro a
  let B := vecMulVec ((q ⬝ᵥ v)⁻¹ • a) v
  let c := (N - t • A) B / (N - t • A) W
  let C := B - c • W
  let D := C - (A C / A M) • M
  have ad : A D = 0 := by
    rw [show D = C - _ from rfl,map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ nm,sub_self]
  have lst : (N - t • A) D = 0 := by
    have u : (N - t • A) M = 0 := by
      rw [LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,show t = _ from rfl,
        div_mul_cancel₀ _ nm,sub_self]
    rw [show D = C - _ from rfl,map_sub,map_smul,u,smul_zero,sub_zero,
      show C = B - _ from rfl,map_sub,map_smul,smul_eq_mul,show c = _ from rfl,
      div_mul_cancel₀ _ nw,sub_self]
  rw [LinearMap.sub_apply,LinearMap.smul_apply,ad,smul_zero,sub_zero] at lst
  refine ⟨⟨D,(space_mem r).mpr ⟨(s _).mp ⟨ad,lst⟩,?_⟩⟩,?_⟩
  · simp only [D,C,B,sub_mulVec,smul_mulVec,hp,wp,outer_apply,dotProduct_comm v p,
      z _ (in_ray p),zero_smul,smul_zero,sub_zero]
  change D *ᵥ q = a
  simp only [D,C,B,sub_mulVec,smul_mulVec,hq,wq,outer_apply,dotProduct_comm v q,
    smul_zero,sub_zero,smul_inv_smul₀ nv]

theorem choose_point (e : Eligible (entries r.A) (entries r.N)) : Nonempty (Point r) := by
  obtain ⟨A,N,h,s⟩ := nice_first e
  let K := {t : ℂ | (entries N - t • entries A).rank ≤ 2}
  let _ : Finite K := (finite_low h.high (entries N)).to_subtype
  let L (t : K) := (rowSpace (entries N - t.val • entries A)).comap (perp r.y).subtype
  obtain ⟨p,np,k⟩ := choose_direction (Sum.elim (r.allBlind) L)
    (perp_dim r.g.toFrame.right_ne)
  refine ⟨⟨p,np,(fun j => k (.inl j)),plane_adjust r h s _ ?_⟩⟩
  intro t u m
  let x : K := ⟨t,u⟩
  have b : 3 ≤ finrank ℂ (L x) := k (.inr x) m
  have a : (L x).map (perp r.y).subtype ≤ rowSpace (entries N - t • entries A) := by
    rintro _ ⟨v,hv,rfl⟩
    exact hv
  have j := Submodule.finrank_mono a
  rw [Submodule.finrank_map_subtype_eq,dimRows] at j
  omega

end Rank41.Slc

#print axioms Rank41.Slc.choose_point
