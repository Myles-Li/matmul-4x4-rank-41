import NineSupport

/-! # Faithful first inputs and support of the recorded columns -/

noncomputable section
namespace Rank41.Nine
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv
open CoefficientRankSum RectangularCompletion

variable {r s : Radial 40} {t : Twv.Frame r}


namespace General
variable (g : General r s t)
include g

variable {u v : localSpace r}
open Ten.Horizontal

theorem read_X (u : localSpace r) :
    Twv.diag r.F r.X (word r u) = Slc.record r.F r.i r.j u.val.val :=
  Slc.divide_at r g.chart.chosen.two _

theorem read_P (u : localSpace r) :
    Twv.diag r.F r.P (word r u) = Slc.record r.F r.i r.j (r.mate u.val) := by
  have e := Ten.word_eq (first_iff.mpr (Slc.P_open r)) (g.carry u) (fun v => by
    rw [Radial.P,vecMul_vecMulVec,map_smul,show model t u r.y = 0 from t.field_y _,smul_zero])
  have a := Slc.swap (Slc.X_open r) (Slc.P_open r) (g.read_X u) e
  rw [r.xinj (a.trans (r.mate_eq u.val).symm)] at e
  exact e

theorem tests (n : u ≠ 0) : Tests r (axis0 r) (word r u) := by
  let I := Finset.univ.filter fun i => word r u i ≠ 0
  have l : plane r ≤ Ten.Horizontal.fixed r I := by
    rw [fixed_iff]
    intro M h
    have z : Twv.diag r.F M (word r u) = 0 := by
      funext i
      change r.F.left i M * word r u i = 0
      by_cases a : word r u i = 0
      · rw [a,mul_zero]
      rw [h.2 i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,a⟩),zero_mul]
    have k {N B : Mat4} (a : Twv.diag r.F N (word r u) = Slc.record r.F r.i r.j B) :
        B ∈ columnsIn (LinearMap.ker M.mulVecLin) := by
      have b : M * B = 0 := by
        rw [← recover _ r.correct,← Slc.diag_record (first_iff.mp h.1),← a,
          Slc.commute,z,map_zero,map_zero]
      intro v
      change M *ᵥ (B *ᵥ v) = 0
      rw [mulVec_mulVec,b,zero_mulVec]
    exact Ten.vanishOn_iff.mpr fun x p => g.plane_le n (k (g.read_X u)) (k (g.read_P u)) p
  intro M h a
  apply fixed_iff.mp (g.outside I l)
  refine ⟨h,fun i p => ?_⟩
  rw [weight_apply] at a
  exact (mul_eq_zero.mp (show r.F.left i M * word r u i = 0 from congrFun a i)).resolve_right
    (Finset.mem_filter.mp p).2

theorem support (n : u ≠ 0) {I : Masks} (i : I ⊆ mask r (word r u)) :
    plane r ≤ carrier (isolated r.F (horizontal r) I) := by
  have k {N B : Mat4} (h : vecMul (axis0 r) B = 0)
      (a : Twv.diag r.F N (word r u) = Slc.record r.F r.i r.j B) :
      B ∈ columnsIn (carrier (isolated r.F (horizontal r) I)) := by
    apply all_columns
    apply (isolated_iff _ _ _ _).mpr
    constructor
    · intro v
      change axis0 r ⬝ᵥ (B *ᵥ v) = 0
      rw [dotProduct_mulVec,h,zero_dotProduct]
    intro l p
    obtain ⟨b,j⟩ := mask_iff.mp (i p)
    have e := congrFun a.symm l
    change ev r.F r.i r.j B l = r.F.left l N * word r u l at e
    rwa [ev,if_neg (fun a => j (r.ij_subset (by simpa using a))),b,mul_zero] at e
  have e : r.pairedGrid u.val (axis0 r) = 0 := u.property
  exact g.plane_le n (k (congrArg Prod.fst (congrArg Subtype.val e)) (g.read_X u))
    (k (congrArg Prod.snd (congrArg Subtype.val e)) (g.read_P u))

end General

end Rank41.Nine

#print axioms Rank41.Nine.General.tests
#print axioms Rank41.Nine.General.support
