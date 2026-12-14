import VerticalZero

/-! # The labels whose first read factors through the distinguished column -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r} {d : Chart t}
open CoefficientRankSum RectangularCompletion


open scoped Classical
namespace Vertical
variable (v : Vertical d)

def flat := Finset.univ.filter fun i : Fin 40 => ∀ M ∈ v.input, r.F.left i M = 0

theorem flat_iff (i : Fin 40) :
    i ∈ v.flat ↔ ∀ M ∈ v.input, r.F.left i M = 0 := by simp [flat]

theorem anchors : r.I ⊆ v.flat := by
  intro i h
  apply (v.flat_iff i).mpr
  intro M p
  have k := first_iff.mp p.1
  exact t.cov _ k.1 k.2 i (r.silent _ h)

def form (i : Fin 40) := (r.F.left i).comp v.lift

theorem factors {i : Fin 40} (f : i ∈ v.flat) {M : Mat4} (h : M ∈ firstSlot r) :
    r.F.left i M = v.form i (M *ᵥ v.z) := by
  have k : M - v.lift (M *ᵥ v.z) ∈ v.input := by
    refine ⟨(firstSlot r).sub_mem h (v.lift_mem _),?_⟩
    change (M - v.lift (M *ᵥ v.z)) *ᵥ v.z = 0
    rw [sub_mulVec,v.lift_at,sub_self]
  exact sub_eq_zero.mp ((map_sub (r.F.left i) M _).symm.trans ((v.flat_iff i).mp f _ k))

theorem fixed (p : d.Intact) : v.silent = v.input := by
  apply le_antisymm (inf_le_left.trans inf_le_left)
  exact fun _ h => ⟨⟨h,(v.zero p h).1⟩,(v.zero p h).2⟩

theorem restriction (p : d.Intact) {u : r.pairSpace} {l : Words 40} (c : Carries r.F r.i r.j (v.mixed u) l) :
    Reads r v.z v.input (v.residual u) l := by
  have h := v.residual_reads c
  rwa [v.fixed p] at h

theorem outside {R : Mat4 →ₗ[ℂ] V} {w : Words 40} (a : Reads r v.z v.input R w)
    {i : Fin 40} (f : i ∉ v.flat) {M : Mat4} (m : M ∈ v.input) :
    r.F.left i M * w i = r.F.right i (vecMulVec v.z (R M)) := by
  rw [v.flat_iff] at f
  push Not at f
  obtain ⟨N,h,n⟩ := f
  exact a _ _ h n _ m

end Vertical

end Rank41.Ten

#print axioms Rank41.Ten.Vertical.factors
#print axioms Rank41.Ten.Vertical.restriction
