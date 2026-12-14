import NearbyFibers
import NiceChart

/-! # Vanishing along the kernel of one high-rank evaluation -/

noncomputable section
namespace Rank41.Pencil
open Module Matrix Rank41.Incidence

open CoefficientRankSum RectangularCompletion


open Filter Topology

theorem reverse_zero {f g : Form} (h : ∀ v, f v = 0 → g v = 0)
    {d : V} (n : g d ≠ 0) (w : V) (hw : g w = 0) : f w = 0 := by
  by_contra z
  have t := h (d - (f d / f w) • w)
    (by rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ z,sub_self])
  rw [map_sub,map_smul,hw,smul_zero,sub_zero] at t
  exact n t

theorem split_linear {a b : ℂ} (h : ∀ᶠ t in 𝓝[≠] (0 : ℂ), a + t * b = 0) :
    a = 0 ∧ b = 0 := by
  have za : a = 0 := by
    by_contra n
    have ev : ∀ᶠ t in 𝓝 (0 : ℂ), a + t * b ≠ 0 :=
      (continuous_const.add (continuous_id.mul continuous_const)).continuousAt.eventually_ne
        (by simpa using n)
    obtain ⟨t,p,q⟩ := (h.and (eventually_nhdsWithin_of_eventually_nhds ev)).exists
    exact q p
  obtain ⟨t,p,q⟩ := (h.and (show ∀ᶠ t in 𝓝[≠] (0 : ℂ), t ≠ 0 from self_mem_nhdsWithin)).exists
  rw [za,zero_add] at p
  exact ⟨za,(mul_eq_zero.mp p).resolve_left q⟩

variable {A N C : LabelRead} {x y b : V}

theorem Residual.single (r : Residual A N C x y) (p : Chart A N x y)
    (a : A (vecMulVec x b) = 0) (n : N (vecMulVec x b) ≠ 0) :
    ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ w, A (vecMulVec w (step y b t)) = 0 → C (vecMulVec w b) = 0 := by
  filter_upwards [r.along b,self_mem_nhdsWithin] with t h nt
  let z := step y b t
  have za : evalCol A z x = 0 := by
    simp [z,step,vecMulVec_add,vecMulVec_smul,p.ax,a]
  have nz : evalCol N z x ≠ 0 := by
    simp only [evalCol_apply,z,step,vecMulVec_add,vecMulVec_smul,map_add,map_smul,p.nx,
      zero_add,smul_eq_mul]
    exact mul_ne_zero nt n
  intro w hw
  let c := evalCol N z w / evalCol N z x
  have ah : evalCol A z (w - c • x) = 0 := by
    rw [map_sub,map_smul,za,smul_zero,sub_zero]
    exact hw
  have nh : evalCol N z (w - c • x) = 0 := by
    rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ nz,sub_self]
  have ch : evalCol C b (w - c • x) = 0 := h _ ah nh
  rw [map_sub,map_smul,evalCol_apply,evalCol_apply,r.row,smul_zero,sub_zero] at ch
  exact ch

theorem Residual.parallel (r : Residual A N C x y) (p : Chart A N x y)
    (a : A (vecMulVec x b) = 0) (n : N (vecMulVec x b) ≠ 0)
    {u : V} (cu : C (vecMulVec u b) ≠ 0) : entries A *ᵥ b ∈ ray (entries A *ᵥ y) := by
  have vanish (w : V) (hw : evalCol C b w = 0) :
      evalCol A y w = 0 ∧ evalCol A b w = 0 := by
    apply split_linear
    filter_upwards [r.single p a n] with t ht
    have k := reverse_zero (f := evalCol A (step y b t)) (g := evalCol C b)
      ht (d := u) cu w hw
    simpa only [evalCol_apply,step,vecMulVec_add,vecMulVec_smul,map_add,map_smul,smul_eq_mul] using k
  obtain ⟨d,e,f⟩ := p.col
  have ad : evalCol A y d ≠ 0 := f.ad.trans_ne one_ne_zero
  by_contra bad
  obtain ⟨w,q,h⟩ := separate_vec bad
  have aw : evalCol A y w = 0 := by
    rw [evalCol_apply,read_outer,dotProduct_comm]
    exact h _ (in_ray _)
  have cw := reverse_zero (f := evalCol C b) (g := evalCol A y)
    (fun v hv => (vanish v hv).1) ad w aw
  have v := (vanish w cw).2
  rw [evalCol_apply,read_outer,dotProduct_comm] at v
  exact q v

end Rank41.Pencil

#print axioms Rank41.Pencil.Residual.parallel
