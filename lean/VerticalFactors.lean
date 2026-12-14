import VerticalSquare

/-! # The two linear factors at every label -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r} {d : Chart t}
open CoefficientRankSum RectangularCompletion

namespace Vertical.Witness
variable {v : Vertical d} (w : v.Witness)


def column (i : Fin 40) := w.l i • v.z - (2 : ℂ) • vectorAt d w.u w.x w.y i

def second (i : Fin 40) := (v.form i).comp ((atCol (w.column i)).comp v.lift)

theorem off (p : d.Intact) {i : Fin 40} (f : i ∉ v.flat) :
    w.x i = 0 ∧ w.y i = 0 ∧ w.l i = 0 :=
  ⟨v.supported (v.reads w.cx) (fun _ m => (v.zero p m).1) f,
   v.supported (v.reads w.cy) (fun _ m => (v.zero p m).2) f,
   v.supported (v.restriction p w.cl) (v.invisible_iff.mp w.h).2 f⟩

theorem outside (p : d.Intact) {i : Fin 40} (f : i ∉ v.flat) : w.column i = 0 := by
  obtain ⟨a,b,c⟩ := w.off p f
  rw [column,vectorAt,a,b,c,zero_smul,zero_smul,zero_smul,add_zero,smul_zero,sub_zero]

theorem anchor {i : Fin 40} (f : i ∈ r.I) (x : V) : v.form i x = 0 :=
  t.cov _ (first_iff.mp (v.lift_mem x)).1 (first_iff.mp (v.lift_mem x)).2 i (r.silent _ f)

theorem kernel (p : d.Intact) (i : Fin 40) {M : Mat4} (m : M ∈ v.input) :
    v.form i (M *ᵥ w.column i) = 0 := by
  by_cases f : i ∈ v.flat
  · by_cases a : i ∈ r.I
    · exact anchor a _
    have h := v.flat_relation p w.cl w.cx w.cy f a m
    rw [(v.invisible_iff.mp w.h).2 _ m,vecMulVec_zero,map_zero,zero_add] at h
    rw [column,mulVec_sub,mulVec_smul,mulVec_smul,show M *ᵥ v.z = 0 from m.2,
      smul_zero,map_sub,map_zero,map_smul,h,smul_zero,sub_zero]
  rw [w.outside p f,mulVec_zero,map_zero]

def condition (i : Fin 40) := (v.form i).comp (atCol (w.column i)) - (w.second i).comp (atCol v.z)

theorem holds (p : d.Intact) (i : Fin 40) : firstSlot r ≤ LinearMap.ker (w.condition i) := by
  intro M m
  have k : M - v.lift (M *ᵥ v.z) ∈ v.input := by
    refine ⟨(firstSlot r).sub_mem m (v.lift_mem _),?_⟩
    change (M - v.lift (M *ᵥ v.z)) *ᵥ v.z = 0
    rw [sub_mulVec,v.lift_at,sub_self]
  have h := w.kernel p i k
  rw [sub_mulVec,map_sub] at h
  exact h

end Vertical.Witness
end Rank41.Ten

#print axioms Rank41.Ten.Vertical.Witness.kernel
#print axioms Rank41.Ten.Vertical.Witness.holds
