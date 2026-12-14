import PlainSquares

/-! # Fitting the uncorrected tensors into the array count -/

noncomputable section
namespace Rank41.Twv
open Module Matrix Rank41.Incidence Rank41.Radial
open Pencil Restriction CoefficientRankSum RectangularCompletion

namespace Frame
open Pencil2 Coordinates

variable {r : Radial 40} (t : Frame r)

local instance (t : Frame r) : AddCommGroup t.blank :=
  Module.addCommMonoidToAddCommGroup ℂ
local instance (t : Frame r) : AddCommGroup t.nullRows :=
  Module.addCommMonoidToAddCommGroup ℂ

variable [FiniteDimensional ℂ t.blank] {w : t.blank →ₗ[ℂ] Words 40}

def grid (a : Pair t.readColumn) (b : r.BroadColumns)
    (h : ∀ T : t.blank, Carries r.F r.i r.j T.val (w T)) :
    Pencil2.System (firstSlot r) t.Coords (Scores t.blank) V where
  F := readings t.readColumn
  R := t.projectionRows.domRestrict (firstSlot r)
  S := (Pencil2.squares r).map (t.packing w)
  fourteen := first_dim r
  two := a.two
  enough := a.all b _ (fun M m e => spread_mem (F := readings t.readColumn)
    (x := (⟨M,m⟩ : firstSlot r)) Submodule.mem_top e)
  single := fun e n => a.single (r := r) (e := e) n _ (fun M m => ⟨⟨M,m⟩,rfl⟩)
  symm := fun M N => ⟨_,square_mem M.property N.property,LinearMap.ext fun v =>
    t.packed_plain h _ M.property _ N.property v⟩

theorem grid_size (a : Pair t.readColumn) (b : r.BroadColumns)
    (h : ∀ T : t.blank, Carries r.F r.i r.j T.val (w T)) :
    finrank ℂ (t.grid a b h).W = finrank ℂ t.fixedKernel := by
  have k := balance (firstSlot r) t.projectionRows
  rw [← LinearMap.range_domRestrict,first_dim] at k
  have j := (t.grid a b h).count
  exact Nat.add_left_cancel (j.trans k.symm)

set_option maxHeartbeats 700000 in
omit [FiniteDimensional ℂ t.blank] in
theorem grid_price (h : ∀ T : t.blank, Carries r.F r.i r.j T.val (w T)) :
    finrank ℂ ((Pencil2.squares r).map (t.packing w)) + finrank ℂ t.fixedKernel ≤
      finrank ℂ (Pencil2.squares r) := by
  refine square_price (r := r) t.fixedKernel inf_le_left (t.packing w) ?_
  intro M m N n
  apply LinearMap.ext
  intro v
  have i : t.projectionRows N v = 0 := LinearMap.congr_fun (LinearMap.mem_ker.mp n.2) v
  have j : t.projectionRows M v = 0 := LinearMap.congr_fun (LinearMap.mem_ker.mp m.2) v
  rw [t.packed_plain h _ m.1 _ n.1,i,j,map_zero,map_zero,add_zero]
  rfl

theorem grid_limit (a : Pair t.readColumn) (b : r.BroadColumns)
    (two : r.I.card = 2) (h : ∀ T : t.blank, Carries r.F r.i r.j T.val (w T)) :
    Pencil2.squares r = supportedOff r.I ∧
    finrank ℂ ((Pencil2.squares r).map (t.packing w)) = 30 ∧
    ∃ v : V, v ≠ 0 ∧ ∀ M ∈ firstSlot r, t.projectionRows M v = 0 := by
  let s := t.grid a b h
  have c : s.size + finrank ℂ s.W ≤ finrank ℂ (Pencil2.squares r) := by
    rw [show finrank ℂ s.W = _ from t.grid_size a b h]
    exact t.grid_price h
  have l := squares_le t.cov
  have k := Submodule.finrank_mono l
  have d := dim_off r.I
  rw [two,Fintype.card_fin] at d
  obtain ⟨u,e,n,j⟩ := t.visible_pair a
  have f : s.Detects e := by
    apply (injective_iff_map_eq_zero _).mpr
    intro M z
    exact Subtype.ext (Subtype.ext (j M.val.val ⟨M.val.property,M.property⟩
      (read_zero t.readColumn z)))
  have p : finrank ℂ s.W ≤ 8 := (t.grid_size a b h).le.trans u
  have off : finrank ℂ (supportedOff r.I) = 38 := Nat.add_left_cancel (n := 2) d
  rw [off] at k
  obtain ⟨a1,a2,v,m,g⟩ := s.limit dimV p n f (by omega)
  exact ⟨Submodule.eq_of_le_of_finrank_le l (by rw [off];omega),a1,v,m,fun M q => g ⟨M,q⟩⟩

end Frame

end Rank41.Twv

#print axioms Rank41.Twv.Frame.grid_limit
