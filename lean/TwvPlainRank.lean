import TwvPlainData

/-! # No rank-one member in the uncorrected coefficient space -/

noncomputable section
namespace Rank41.Twv
open Module Matrix Rank41.Incidence Rank41.Radial
open Pencil Restriction CoefficientRankSum RectangularCompletion

variable {r : Radial 40} {D : Submodule ℂ V}

namespace Frame
variable (t : Frame r)

theorem pieces_rank (no : NoColumn r) {T : t.blank} (n : T ≠ 0) :
    2 ≤ finrank ℂ (LinearMap.range (t.pieces T)) := by
  let A := LinearMap.range (t.pieces T)
  have a : A ≠ ⊥ := by
    intro k
    apply n
    apply Subtype.ext
    apply LinearMap.ext
    intro c
    have z : t.pieces T c = 0 := by rw [LinearMap.range_eq_bot.mp k];rfl
    rw [← t.piece_base,z]
    exact map_zero t.base
  by_contra! small
  have d : finrank ℂ A = 1 := le_antisymm (Nat.le_of_lt_succ small) (positive_sub a)
  obtain ⟨u,m,nu⟩ := Submodule.exists_mem_ne_zero_of_ne_bot a
  have e (c) : ∃ l : ℂ, T.val c = l • t.base u.val := by
    obtain ⟨l,h⟩ := line_scale d m nu (show t.pieces T c ∈ A from ⟨_,rfl⟩)
    exact ⟨l,by rw [← t.piece_base,← h,Submodule.coe_smul,map_smul]⟩
  obtain ⟨x,h⟩ := rowTerm_exists e
  have nx : x ≠ 0 := by
    intro z
    apply n
    apply Subtype.ext
    apply LinearMap.ext
    intro c
    rw [h,rowTerm_eq,z,dotProduct_zero,zero_smul]
    rfl
  have k := t.compatible_blank T
  rw [h] at k
  exact t.single_obstruction no nx (show u.val ≠ 0 from fun e => nu (Subtype.ext e))
    ((t.null_iff _).mp u.property) k

abbrev Coords := t.nullRows →ₗ[ℂ] ℂ

def readColumn : t.Coords →ₗ[ℂ] t.blank →ₗ[ℂ] V where
  toFun e := LinearMap.pi fun i => e.comp
    ((LinearMap.applyₗ (Pi.single i 1)).comp t.pieces)
  map_add' _ _ := LinearMap.ext fun _ => rfl
  map_smul' _ _ := LinearMap.ext fun _ => rfl

theorem column_dot (e : t.Coords) (T : t.blank) (b : V) :
    b ⬝ᵥ t.readColumn e T = e (t.pieces T b) := by
  change ∑ i, b i * e (t.pieces T (Pi.single i 1)) = _
  conv_rhs => rw [← coord_sum b,map_sum,map_sum]
  simp only [map_smul,smul_eq_mul]


local instance (t : Frame r) : AddCommGroup t.blank :=
  Module.addCommMonoidToAddCommGroup ℂ

theorem columns_regular (no : NoColumn r) (dim : finrank ℂ t.nullRows = 3) :
    Coordinates.Regular t.readColumn := by
  let : AddCommGroup t.nullRows := Module.addCommMonoidToAddCommGroup ℂ
  intro T n
  have h : rk (t.pieces T).dualMap ≤ rk (t.readColumn.flip T) := by
    apply rk_mono
    intro e z
    apply LinearMap.ext
    intro b
    change e (t.pieces T b) = 0
    rw [← t.column_dot,show t.readColumn e T = 0 from z,dotProduct_zero]
  rw [rk,LinearMap.finrank_range_dualMap_eq_finrank_range] at h
  have l := (t.pieces_rank no n).trans h
  have a := (t.readColumn.flip T).finrank_range_add_finrank_ker
  have d : finrank ℂ t.Coords = 3 := by
    change finrank ℂ (t.nullRows →ₗ[ℂ] ℂ) = 3
    rw [finrank_linearMap,finrank_self,mul_one,dim]
  rw [d] at a
  exact (show ∀ a b : ℕ, 2 ≤ a → a+b=3 → b≤1 by intros;omega) _ _ l a

end Frame

end Rank41.Twv

#print axioms Rank41.Twv.Frame.columns_regular
