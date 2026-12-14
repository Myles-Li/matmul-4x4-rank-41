import TurnPairs

/-! # Rotation on the row relation -/

noncomputable section
namespace Rank41.Radial
open Module Matrix Rank41.Incidence
variable {n : ℕ} (r : Radial n)

open Restriction Pencil

open Filter Topology
open scoped Matrix.Norms.Elementwise

variable {r s : Radial n} {t : ℂ} (k : r.Turn s t)
include k


theorem Turn.scaled (w : Words n) :
    s.scale s.P (w + t • r.scale r.P w) = r.scale r.P w := by
  funext i
  by_cases h : i ∈ r.I
  · have a := r.g.pure_respects r.pure i (r.silent i h)
    simp only [scale_apply,k.P,k.F,a,zero_div,zero_mul]
  have e := r.active_nonzero i h
  have a := s.active_nonzero i (by rwa [k.I])
  rw [k.F,k.X,map_add,map_smul,smul_eq_mul] at a
  rw [scale_apply,k.P,k.F,k.X,map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    smul_eq_mul,scale_apply]
  rw [div_mul_eq_mul_div,div_eq_iff a]
  field_simp [e]

theorem Turn.rows (c : r.Covered) {u v : V} (p : (u,v) ∈ r.E) :
    (u + t • v,v) ∈ s.E := by
  intro z _
  obtain ⟨w,h,k₁,k₂⟩ := p z (Or.inr c)
  refine ⟨w + t • r.scale r.P w,?_,?_,?_⟩
  · intro i hi
    rw [k.I] at hi
    rw [Pi.add_apply,Pi.smul_apply,scale_apply,h i hi,mul_zero,smul_zero,add_zero]
  · change out s.F _ = vecMulVec z (u + t • v)
    rw [k.F,map_add,map_smul,k₁,vecMulVec_add,vecMulVec_smul]
    exact congrArg (fun M => vecMulVec z u + t • M) k₂
  · rw [decode,LinearMap.comp_apply,k.scaled,k.F]
    exact k₂

theorem Turn.broad (a : r.BroadColumns) : s.BroadColumns := by
  rw [BroadColumns,A,N,k.i,k.j,k.F]
  exact a


theorem Turn.s_le : finrank ℂ r.simult ≤ finrank ℂ s.simult := by
  let L : End ℂ (Words n) := LinearMap.id + t • r.scale r.P
  have l (w : r.simult) : L w.val ∈ s.simult := by
    obtain ⟨a,b⟩ := w.property
    have d : out r.F (r.scale r.P w.val) = 0 := b
    obtain ⟨m,o⟩ := (r.memS _).mp a
    refine ⟨(s.memS _).mpr ?_,?_⟩
    · constructor
      · change out s.F (w.val + t • r.scale r.P w.val) = 0
        rw [k.F,map_add,map_smul,m,d,smul_zero,add_zero]
      intro i hi
      rw [k.I] at hi
      change w.val i + t • r.scale r.P w.val i = 0
      rw [scale_apply,o i hi,mul_zero,smul_zero,add_zero]
    · change out s.F (s.scale s.P (w.val + t • r.scale r.P w.val)) = 0
      rw [k.scaled,k.F,d]
  let D := (L.domRestrict r.simult).codRestrict s.simult l
  apply LinearMap.finrank_le_finrank_of_injective (f := D)
  intro x y e
  have a : x.val + t • r.scale r.P x.val = y.val + t • r.scale r.P y.val :=
    congrArg Subtype.val e
  have q := congrArg (s.scale s.P) a
  rw [k.scaled,k.scaled] at q
  rw [q] at a
  exact Subtype.ext (add_right_cancel a)

theorem Turn.s_eq : finrank ℂ r.simult = finrank ℂ s.simult :=
  le_antisymm k.s_le k.reverse.s_le

end Rank41.Radial

#print axioms Rank41.Radial.Turn.rows
#print axioms Rank41.Radial.Turn.s_eq
