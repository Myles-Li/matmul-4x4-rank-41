import PencilFrame

/-!
# The incidence curve and its tangent
An explicit path gives a lift of every permitted first-order variation.
All finite avoidance below uses the usual topology on ℂ.
-/

noncomputable section
namespace Rank41
open Module Matrix Filter Topology

def tangent {K : Type*} [Field K] (x y a b : V4 K) : M4 K :=
  vecMulVec a y + vecMulVec x b

namespace Incidence

abbrev V := V4 ℂ
abbrev R := Read4 ℂ

def step (y b : V) (t : ℂ) := y + t • b

def minor (A N : R) (d e z : V) : ℂ :=
  A (vecMulVec d z) * N (vecMulVec e z) - A (vecMulVec e z) * N (vecMulVec d z)

def adjD (N : R) (d e z : V) : V :=
  N (vecMulVec e z) • d - N (vecMulVec d z) • e

def adjE (A : R) (d e z : V) : V :=
  A (vecMulVec d z) • e - A (vecMulVec e z) • d

theorem adjD_apply (A N : R) (d e z : V) :
    A (vecMulVec (adjD N d e z) z) = minor A N d e z := by
  change evalCol A z (adjD N d e z) = _
  rw [adjD,map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,evalCol_apply,evalCol_apply]
  unfold minor
  ring

theorem adjE_apply (A N : R) (d e z : V) :
    N (vecMulVec (adjE A d e z) z) = minor A N d e z := by
  change evalCol N z (adjE A d e z) = _
  rw [adjE,map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,evalCol_apply,evalCol_apply]
  rfl

@[simp] theorem minor_self (A : R) (d e z : V) : minor A A d e z = 0 := by
  unfold minor
  ring

def corr (A N : R) (d e a b z : V) : V :=
  A (vecMulVec a b) • adjD N d e z + N (vecMulVec a b) • adjE A d e z

def path (A N : R) (x y d e a b : V) (t : ℂ) : V :=
  minor A N d e (step y b t) • step x a t - t ^ 2 • corr A N d e a b (step y b t)

theorem on_corr (L A N : R) (d e a b z : V) :
    L (vecMulVec (corr A N d e a b z) z) =
      A (vecMulVec a b) * minor L N d e z + N (vecMulVec a b) * minor A L d e z := by
  rw [corr,add_vecMulVec,smul_vecMulVec,smul_vecMulVec,map_add,map_smul,map_smul,
    smul_eq_mul,smul_eq_mul,adjD_apply,adjE_apply]

theorem expand (L : R) (x y a b : V) (t : ℂ) :
    L (vecMulVec (step x a t) (step y b t)) =
      L (vecMulVec x y) + t * L (tangent x y a b) + t ^ 2 * L (vecMulVec a b) := by
  simp only [step,tangent,add_vecMulVec,smul_vecMulVec,vecMulVec_add,vecMulVec_smul,
    map_add,map_smul,smul_eq_mul]
  ring

theorem on_path (L A N : R) (x y d e a b : V) (t : ℂ) :
    L (vecMulVec (path A N x y d e a b t) (step y b t)) =
    minor A N d e (step y b t) *
      (L (vecMulVec x y) + t * L (tangent x y a b) + t ^ 2 * L (vecMulVec a b)) -
    t ^ 2 * L (vecMulVec (corr A N d e a b (step y b t)) (step y b t)) := by
  change evalCol L (step y b t) (path A N x y d e a b t) = _
  rw [path,map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,evalCol_apply,
    evalCol_apply,expand]

variable {A N : R} {x y d e c : V}

@[simp] theorem step_zero (x a : V) : step x a 0 = x := by simp [step]

theorem minor_one (fr : Frame A N x y d e c) : minor A N d e y = 1 := by
  simp [minor,fr.ad,fr.ne,fr.ae,fr.nd]

theorem path_zero (fr : Frame A N x y d e c) (a b : V) :
    path A N x y d e a b 0 = x := by simp [path,minor_one fr]

theorem stays (fr : Frame A N x y d e c) {a b : V}
    (ha : A (tangent x y a b) = 0) (hn : N (tangent x y a b) = 0) (t : ℂ) :
    A (vecMulVec (path A N x y d e a b t) (step y b t)) = 0 ∧
    N (vecMulVec (path A N x y d e a b t) (step y b t)) = 0 := by
  constructor
  · rw [on_path,on_corr,fr.ax,ha,minor_self]
    ring
  · rw [on_path,on_corr,fr.nx,hn,minor_self]
    ring

theorem cont_outer {T : Type*} [TopologicalSpace T] {z w : T → V} (L : R) (hz : Continuous z) (hw : Continuous w) :
    Continuous (fun t => L (vecMulVec (z t) (w t))) :=
  L.continuous_of_finiteDimensional.comp (hz.matrix_vecMulVec hw)

@[fun_prop] theorem cont_step (y b : V) : Continuous (step y b) :=
  continuous_const.add (continuous_id.smul continuous_const)

@[fun_prop] theorem cont_minor (A N : R) (d e : V) : Continuous (minor A N d e) := by
  unfold minor
  exact ((cont_outer A continuous_const continuous_id).mul
    (cont_outer N continuous_const continuous_id)).sub
    ((cont_outer A continuous_const continuous_id).mul (cont_outer N continuous_const continuous_id))

@[fun_prop] theorem cont_corr (A N : R) (d e a b : V) : Continuous (corr A N d e a b) := by
  have aux (L : R) (u : V) : Continuous (fun z : V => L (vecMulVec u z)) :=
    (evalRow L u).continuous_of_finiteDimensional
  unfold corr adjD adjE
  fun_prop (disch := apply aux)

@[fun_prop] theorem cont_path (A N : R) (x y d e a b : V) :
    Continuous (path A N x y d e a b) := by
  unfold path
  fun_prop

/-- Solutions in the same chart remain regular at sufficiently small times. -/
theorem regular (fr : Frame A N x y d e c) {a b : V}
    (ha : A (tangent x y a b) = 0) (hn : N (tangent x y a b) = 0) :
    ∀ᶠ t in 𝓝 (0 : ℂ), ∃ d' e',
      Frame A N (path A N x y d e a b t) (step y b t) d' e' c := by
  have h₁ : ∀ᶠ t in 𝓝 (0 : ℂ), minor A N d e (step y b t) ≠ 0 :=
    ((cont_minor A N d e).comp (cont_step y b)).continuousAt.eventually_ne
      (by simp [minor_one fr])
  have h₂ : ∀ᶠ t in 𝓝 (0 : ℂ), A (vecMulVec (path A N x y d e a b t) c) ≠ 0 :=
    (cont_outer A (cont_path A N x y d e a b) continuous_const).continuousAt.eventually_ne
      (by simpa [path_zero fr] using fr.step)
  filter_upwards [h₁,h₂] with t ht hc
  let z := step y b t
  let δ := minor A N d e z
  obtain ⟨u,v⟩ := stays fr ha hn t
  refine ⟨δ⁻¹ • adjD N d e z,δ⁻¹ • adjE A d e z,u,v,?_,?_,?_,?_,hc⟩
  · rw [smul_vecMulVec,map_smul,smul_eq_mul,adjD_apply]
    exact inv_mul_cancel₀ ht
  · rw [smul_vecMulVec,map_smul,adjD_apply,minor_self,smul_zero]
  · rw [smul_vecMulVec,map_smul,adjE_apply,minor_self,smul_zero]
  · rw [smul_vecMulVec,map_smul,smul_eq_mul,adjE_apply]
    exact inv_mul_cancel₀ ht

/-- Compute the linear term with a continuous difference quotient. -/
theorem linear_term (fr : Frame A N x y d e c) (L : R) {a b : V}
    (hz : L (vecMulVec x y) = 0)
    (ht : ∀ᶠ t in 𝓝 (0 : ℂ), L (vecMulVec (path A N x y d e a b t) (step y b t)) = 0) :
    L (tangent x y a b) = 0 := by
  let q := fun t : ℂ => minor A N d e (step y b t) *
    (L (tangent x y a b) + t * L (vecMulVec a b)) -
    t * L (vecMulVec (corr A N d e a b (step y b t)) (step y b t))
  have cont : Continuous q := by
    have u := cont_outer L ((cont_corr A N d e a b).comp (cont_step y b)) (cont_step y b)
    simp only [Function.comp_def] at u
    exact (((cont_minor A N d e).comp (cont_step y b)).mul
      (continuous_const.add (continuous_id.mul continuous_const))).sub (continuous_id.mul u)
  have eq : q =ᶠ[𝓝[≠] (0 : ℂ)] fun _ => 0 := by
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds ht,self_mem_nhdsWithin] with t h hne
    apply (mul_eq_zero.mp (show t * q t = 0 by
      rw [on_path,hz] at h
      unfold q
      linear_combination h)).resolve_left hne
  have he := tendsto_nhds_unique
    ((cont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds)
    (tendsto_const_nhds.congr' eq.symm)
  simpa [q,minor_one fr] using he

end Incidence
end Rank41
