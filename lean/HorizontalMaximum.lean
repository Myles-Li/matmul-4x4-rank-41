import VerticalExclusion

/-! # Simultaneous maximal row ranks for a finite list of matrix spaces -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r} {d : Chart t}
open CoefficientRankSum RectangularCompletion


open Filter Topology Motion

namespace Horizontal

def Peak (W : Submodule ℂ Mat4) (b : V) :=
  ∀ c : V, finrank ℂ (W.map (atRow c)) ≤ finrank ℂ (W.map (atRow b))

def scan : V →ₗ[ℂ] Mat4 →ₗ[ℂ] V where
  toFun := atRow
  map_add' a b := LinearMap.ext fun M => add_vecMul M a b
  map_smul' c a := LinearMap.ext fun M => smul_vecMul c a M

theorem maximal {ι : Type} [Finite ι] (S : ι → Submodule ℂ Mat4) :
    General (fun b => ∀ i, Peak (S i) b) := by
  classical
  let val (b : V) (i : ι) : Fin (finrank ℂ Mat4 + 1) :=
    ⟨finrank ℂ ((S i).map (atRow b)), Nat.lt_succ_of_le
      ((Submodule.finrank_map_le _ _).trans (S i).finrank_le)⟩
  have up (b c : V) : ∀ᶠ t : ℂ in cofinite, val b ≤ val (c - t • b) := by
    simp only [Pi.le_def]
    apply eventually_all.mpr
    intro i
    let f (a : V) := (scan a).domRestrict (S i)
    have e (t : ℂ) : f (c - t • b) = f c - t • f b := by
      dsimp only [f];rw [map_sub,map_smul];rfl
    filter_upwards [keep_rank (f b) (f c)] with t k
    change finrank ℂ ((S i).map (atRow b)) ≤ finrank ℂ ((S i).map (atRow (c - t • b)))
    rw [← LinearMap.range_domRestrict,← LinearMap.range_domRestrict]
    rw [← e] at k
    exact k
  constructor
  · obtain ⟨_,⟨b,rfl⟩,m⟩ := Set.Finite.exists_maximal (Set.toFinite (Set.range val))
      (Set.range_nonempty _)
    refine ⟨b,fun i c => ?_⟩
    obtain ⟨t,h,k,n⟩ := ((up b c).and (((show Function.Injective (fun t : ℂ => t⁻¹) from inv_injective).tendsto_cofinite.eventually
      (up c b)).and (eventually_cofinite_ne 0))).exists
    have e : val c i ≤ val (b - t⁻¹ • c) i := k i
    apply le_trans (le_trans e ?_) (m ⟨_,rfl⟩ h i)
    change finrank ℂ ((S i).map (atRow (b - t⁻¹ • c))) ≤ finrank ℂ ((S i).map (atRow (c - t • b)))
    rw [← LinearMap.range_domRestrict,← LinearMap.range_domRestrict]
    apply rk_mono
    intro x z
    change vecMul (c - t • b) x.val = 0 at z
    change vecMul (b - t⁻¹ • c) x.val = 0
    rw [sub_vecMul,smul_vecMul,sub_eq_zero] at z
    rw [sub_vecMul,smul_vecMul,z,inv_smul_smul₀ n,sub_self]
  intro b hb c
  filter_upwards [up b c] with t k using fun i a => (hb i a).trans (k i)

end Horizontal

end Rank41.Ten

#print axioms Rank41.Ten.Horizontal.maximal
