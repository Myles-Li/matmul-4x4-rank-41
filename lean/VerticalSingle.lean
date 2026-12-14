import VerticalSix

/-! # All rows of the quadratic identity lie on one line -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r} {d : Chart t}
open CoefficientRankSum RectangularCompletion

namespace Vertical.Witness
variable {v : Vertical d} (w : v.Witness)


theorem kill (p : d.Intact) (g : r.BroadColumns) {a b : V} (n : w.component b a ≠ 0) :
    LinearMap.ker (w.component b) ≤ LinearMap.ker w.q := by
  let B := LinearMap.ker (w.component b)
  let S := native r v.flat
  have e : S.map (read r b) = ⊤ :=
    top_unique (w.covers (Submodule.mem_top (x := a)) n (fun x _ => w.inside p x))
  let U := S ⊓ LinearMap.ker (read r b)
  have k : finrank ℂ U = 2 := by
    have h := Twv.balance S (read r b)
    rw [e,finrank_top,dimV,show finrank ℂ S = 6 from w.six p g] at h
    exact Nat.add_left_cancel h
  intro x m
  by_contra q
  obtain ⟨c,u⟩ := normalized_dot (show w.q x ≠ 0 from q)
  have y : w.component c x ≠ 0 := by
    change c ⬝ᵥ w.q x ≠ 0
    rw [dotProduct_comm,u];exact one_ne_zero
  have l : B ≤ U.map (read r c) := by
    apply w.covers m y
    intro x a
    refine ⟨w.inside p _,LinearMap.mem_ker.mpr ?_⟩
    rw [w.read_values,LinearMap.mem_ker.mp a,mul_zero,zero_smul]
  have z := (Submodule.finrank_mono l).trans (Submodule.finrank_map_le _ _)
  rw [k,show finrank ℂ B = 3 from hyperplane n] at z
  contradiction

theorem line (p : d.Intact) (g : r.BroadColumns) {a b : V} (n : w.component b a ≠ 0) (x : V) :
    w.q x ∈ ray (w.q a) := by
  let c := w.component b x / w.component b a
  have k : x - c • a ∈ LinearMap.ker (w.component b) := by
    rw [LinearMap.mem_ker,map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ n,sub_self]
  have h := LinearMap.mem_ker.mp (w.kill p g n k)
  rw [map_sub,map_smul,sub_eq_zero] at h
  exact Submodule.mem_span_singleton.mpr ⟨c,h.symm⟩

end Vertical.Witness
end Rank41.Ten

#print axioms Rank41.Ten.Vertical.Witness.kill
#print axioms Rank41.Ten.Vertical.Witness.line
