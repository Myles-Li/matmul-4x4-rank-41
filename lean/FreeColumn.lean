import PencilPoint
import NiceChart

/-! # A finite avoidance condition for supports of first reads -/

noncomputable section
namespace Rank41.Pencil
open Module Matrix Rank41.Incidence

open CoefficientRankSum RectangularCompletion


open Filter Topology

variable {ι : Type} [Fintype ι] (F : Square ℂ ι)

def rowTests (s : Set ι) : Submodule ℂ V where
  carrier := {w | ∀ M : Mat4, (∀ i ∈ s, F.left i M = 0) → ∀ u, ∀ i ∈ s,
    F.left i (vecMulVec (M *ᵥ u) w) = 0}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb M h u i hi
    rw [vecMulVec_add,map_add,ha M h u i hi,hb M h u i hi,zero_add]
  smul_mem' := by
    intro c a ha M h u i hi
    rw [vecMulVec_smul,map_smul,ha M h u i hi,smul_zero]

def FreeAt (y : V) := ∀ s : Set ι, y ∈ rowTests F s → rowTests F s = ⊤

variable {F} {A N : LabelRead} {x y : V}

theorem Point.free (g : Point F A N x y) :
    ∃ x' y', Point F A N x' y' ∧ FreeAt F y' := by
  let I := {s : Set ι // rowTests F s ≠ ⊤}
  let H := fun s : I => rowTests F s.val
  obtain ⟨v,avoid⟩ := Submodule.exists_forall_notMem_of_forall_ne_top H (fun s => s.property)
  have all : ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ i, step y v t ∉ H i :=
    eventually_all.mpr fun i => escape_along _ (avoid i) _
  obtain ⟨t,⟨u,p,_⟩,h⟩ :=
    ((eventually_nhdsWithin_of_eventually_nhds (g.move v)).and all).exists
  exact ⟨u,_,p,fun s hs => by_contradiction fun n => h ⟨s,n⟩ hs⟩

theorem col_test (h : Correct F) (L : Submodule ℂ V) {M : Mat4} {z : V} (nz : z ≠ 0)
    (all : ∀ i, F.left i M ≠ 0 → F.output i *ᵥ z ∈ L) (u : V) : M *ᵥ u ∈ L := by
  obtain ⟨w,hw⟩ := normalized_dot nz
  let B := vecMulVec u w
  have eq : B *ᵥ z = u := by rw [show B = _ from rfl,outer_apply,dotProduct_comm,hw,one_smul]
  rw [← eq,mulVec_mulVec,← recover _ h]
  change atCol z (∑ i, send F M B i • F.output i) ∈ L
  rw [map_sum]
  apply L.sum_mem
  intro i _
  rw [map_smul,atCol_apply]
  by_cases t : F.left i M = 0
  · simp [t]
  exact L.smul_mem _ (all i t)

theorem FreeAt.line (p : FreeAt F y) (h : Correct F) (ny : y ≠ 0)
    {a z : V} (nz : z ≠ 0) (all : ∀ i, F.left i (vecMulVec a y) ≠ 0 →
      F.output i *ᵥ z ∈ ray a) (w : V) :
    Respects F (vecMulVec a y) (vecMulVec a w) := by
  let X := vecMulVec a y
  let s := {i | F.left i X = 0}
  have m : y ∈ rowTests F s := by
    intro M hm u i hi
    have img : M *ᵥ u ∈ ray a := col_test h _ nz (fun j t => all j (fun e => t (hm j e))) u
    obtain ⟨c,ec⟩ := Submodule.mem_span_singleton.mp img
    rw [← ec,smul_vecMulVec,map_smul,show F.left i (vecMulVec a y) = 0 from hi,smul_zero]
  obtain ⟨v,hv⟩ := normalized_dot ny
  intro i hi
  have t : w ∈ rowTests F s := by rw [p s m]; exact Submodule.mem_top
  have k := t X (fun _ f => f) v i hi
  rwa [show X = _ from rfl,outer_apply,hv,one_smul] at k

end Rank41.Pencil

#print axioms Rank41.Pencil.Point.free
#print axioms Rank41.Pencil.FreeAt.line
