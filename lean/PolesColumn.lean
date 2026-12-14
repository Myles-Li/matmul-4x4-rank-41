import PolesMask
import CubGeneric

/-! # Rank tests on a general common column -/

noncomputable section
namespace Rank41.Poles
open Module Matrix Rank41.Incidence Radial Motion Extn
variable {n : ℕ} {r : Radial n}


open Pencil Restriction CoefficientRankSum RectangularCompletion
open scoped Classical

variable {F : Square ℂ (Fin n)} {s : Finset (Fin n)} {z : V}

def Sharp (F : Square ℂ (Fin n)) (z : V) := MaximalAt (Cub.reads F) z

theorem test_eq {i : Fin n} (hi : i ∈ s) (x : V) :
    Cub.reads F s z x i = F.right i (vecMulVec z x) := by
  have e : F.transpose.left i (vecMulVec x z) = F.right i (vecMulVec z x) := by
    change F.right i (trMat (vecMulVec x z)) = _
    rw [tr_outer]
  simpa [Cub.reads,maskRows,hi] using e

theorem test_zero {x : V} :
    Cub.reads F s z x = 0 ↔ ∀ i ∈ s, F.right i (vecMulVec z x) = 0 := by
  constructor
  · intro h i hi
    rw [← test_eq hi,h]
    rfl
  intro h
  funext i
  by_cases hi : i ∈ s
  · rw [test_eq hi,h i hi]; rfl
  simp [Cub.reads,maskRows,hi]

theorem sum_columns (A : Mat4) :
    A = ∑ i : Fin 4, vecMulVec (A *ᵥ Pi.single i 1) (Pi.single i 1) := by
  ext i j
  simp [Matrix.sum_apply,vecMulVec_apply,Pi.single_apply]

theorem Sharp.sees (p : Sharp F z) {i : Fin n}
    (h : ∀ x, F.right i (vecMulVec z x) = 0) : F.right i = 0 := by
  have a : Cub.reads F {i} z = 0 := LinearMap.ext fun x => test_zero.mpr (by simpa using h x)
  have g (y : V) : Cub.reads F {i} y = 0 := by
    have d := p {i} y
    rw [a] at d
    unfold rk at d
    rw [LinearMap.range_zero,finrank_bot] at d
    exact LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero d))
  apply LinearMap.ext
  intro A
  rw [sum_columns A,map_sum,LinearMap.zero_apply]
  exact Finset.sum_eq_zero fun j _ => test_zero.mp (LinearMap.congr_fun (g _) _) _ (by simp)

abbrev axisMap (F : Square ℂ (Fin n)) (i : Fin n) :=
  (entries (F.right i)).transpose.mulVecLin

theorem axis_value (i : Fin n) (x y : V) :
    F.right i (vecMulVec x y) = y ⬝ᵥ axisMap F i x := by
  rw [read_outer',dotProduct_comm]
  rfl

theorem test_pair (p : Sharp F z) (small : rk (Cub.reads F s z) ≤ 1)
    {i j : Fin n} (hi : i ∈ s) (hj : j ∈ s)
    {x d e : V} (a : Tests (axisMap F i x) (axisMap F j x) d e) : False := by
  let R := Cub.reads F s x
  have eq (k : Fin n) (hk : k ∈ s) (v : V) : R v k = v ⬝ᵥ axisMap F k x :=
    (test_eq hk v).trans (axis_value _ _ _)
  have nz : R d ≠ 0 := fun h => one_ne_zero (a.ad.symm.trans
    ((eq i hi d).symm.trans (congrFun h i)))
  have l : LinearMap.range R ≤ Submodule.span ℂ {R d} :=
    (Submodule.eq_of_le_of_finrank_le
      ((Submodule.span_singleton_le_iff_mem _ _).mpr (show R d ∈ LinearMap.range R from ⟨_,rfl⟩))
      (((p s x).trans small).trans (finrank_span_singleton nz).ge)).ge
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (l (show R e ∈ LinearMap.range R from ⟨_,rfl⟩))
  have u := congrFun hc j
  rw [Pi.smul_apply,eq _ hj,eq _ hj,a.nd,a.ne,smul_zero] at u
  exact zero_ne_one u

theorem high_axis (p : Sharp F z) (small : rk (Cub.reads F s z) ≤ 1)
    {i : Fin n} (hi : i ∈ s) (d : 2 ≤ rk (axisMap F i)) (j : Fin n) (hj : j ∈ s) :
    ∃ c : ℂ, F.right j = c • F.right i := by
  have a : ∃ c : ℂ, ∀ x, axisMap F j x = c • axisMap F i x := by
    by_contra! no
    obtain ⟨x,d',e',h⟩ := independent_high (axisMap F i) (axisMap F j) d
      (fun c t => by obtain ⟨a,ha⟩ := no c; exact ha (t a))
    exact test_pair p small hi hj h
  obtain ⟨c,hc⟩ := a
  refine ⟨c,entries_inj ?_⟩
  rw [map_smul]
  apply Matrix.transpose_injective
  apply Matrix.mulVec_injective
  funext x
  rw [transpose_smul,smul_mulVec]
  exact hc x

end Rank41.Poles

#print axioms Rank41.Poles.Sharp.sees
#print axioms Rank41.Poles.high_axis

