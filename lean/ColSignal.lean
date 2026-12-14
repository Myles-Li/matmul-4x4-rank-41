import ColKernel

/-! # A weighted square identity on the active labels -/

noncomputable section
namespace Rank41.Column
open Module Matrix Rank41.Incidence

open Restriction Pencil Radial

open CoefficientRankSum RectangularCompletion
open Rank41.Cub
variable {F : Square ℂ (Fin 40)} {z h : V} {s : Finset (Fin 40)} {K : Submodule ℂ Mat4}


open Twv
variable {r : Radial 40} {u : Words 40} {R : Mat4 →ₗ[ℂ] V}

def signal (r : Radial 40) (u : Words 40) : firstSlot r →ₗ[ℂ] (↥(marks r u) → ℂ) :=
  LinearMap.pi fun i => (r.F.left i.val).domRestrict (firstSlot r)

def synth (r : Radial 40) (u : Words 40) : (↥(marks r u) → ℂ) →ₗ[ℂ] Mat4 :=
  (out (retain r.F (marks r u))).comp (LinearMap.mulLeft ℂ (coordinateMap (marks r u) u))

theorem synth_single (i : ↥(marks r u)) :
    synth r u (Pi.single i 1) = u i.val • r.F.output i.val := by
  simp [synth,out,Pi.single_apply,coordinateMap,retain]

theorem output_mem (i : Fin 40) (h : i ∈ marks r u) :
    r.F.output i ∈ LinearMap.range (synth r u) := by
  apply ((LinearMap.range (synth r u)).smul_mem_iff ((marks_iff _).mp h).2).mp
  exact ⟨_,synth_single ⟨i,h⟩⟩

namespace Data
variable (d : Data r z u R)
include d

theorem synth_square (M : firstSlot r) :
    synth r u (signal r u M * signal r u M) =
      (2 : ℂ) • vecMulVec (column r z M) (reduceRow r R M) := by
  let f (i : Fin 40) := (r.F.left i M.val * (r.F.left i M.val * u i)) • r.F.output i
  have sub (i) (hi : f i ≠ 0) : i ∈ marks r u := by
    have a : r.F.left i M.val ≠ 0 := fun q => hi (by unfold f;rw [q,zero_mul,zero_smul])
    have b : u i ≠ 0 := fun q => hi (by unfold f;rw [q,mul_zero,mul_zero,zero_smul])
    obtain ⟨g,h⟩ := first_iff.mp M.property
    exact (marks_iff _).mpr ⟨fun k => a (r.covers d.two M.val g h i (r.silent i k)),b⟩
  refine Eq.trans ?_ (d.square M.val (first_iff.mp M.property))
  refine Eq.trans ?_ ((Finset.sum_subtype (F := inferInstanceAs (Fintype ↥(marks r u))) (marks r u) (fun i => (Iff.rfl : i ∈ marks r u ↔ i ∈ marks r u)) f).symm.trans
    (Fintype.sum_subset sub))
  change (∑ i : ↥(marks r u), (u i.val * (r.F.left i.val M.val * r.F.left i.val M.val)) •
    r.F.output i.val) = _
  apply Finset.sum_congr rfl
  intro i _
  unfold f
  rw [mul_comm (u i.val),mul_assoc]

theorem packet : Packet (column r z) (reduceRow r R) (signal r u) (synth r u) := by
  refine ⟨d.onto,?_,?_⟩
  · intro M N
    have h := d.synth_square (M+N)
    rw [map_add,add_mul,mul_add,mul_add,mul_comm (signal r u N) (signal r u M),
      map_add,map_add,map_add,d.synth_square M,d.synth_square N,map_add,map_add,
      add_vecMulVec,vecMulVec_add,vecMulVec_add,smul_add,smul_add,smul_add] at h
    ext i j
    have e := congrArg (fun L : Mat4 => L i j) h
    simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul] at e ⊢
    linear_combination e / 2
  intro i
  exact ⟨⟨r.X,first_iff.mpr ⟨r.g.ax,r.g.nx⟩⟩,r.active_nonzero i ((marks_iff _).mp i.property).1⟩

end Data

end Rank41.Column

#print axioms Rank41.Column.Data.packet
