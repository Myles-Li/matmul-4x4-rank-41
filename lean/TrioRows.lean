import TrioInputs

/-! # A row space of dimension at least three survives the restriction -/

noncomputable section
namespace Rank41.Radial.Quint
open Module Matrix Rank41.Incidence Restriction Pencil
open CoefficientRankSum RectangularCompletion Twv

variable {r s : Radial 40} {h k : V}

namespace Trio
variable (a : Trio r s h k)


theorem three_rows (p : Augmented r.F r.y) (n : finrank ℂ a.remaining ≤ 5)
    {D : Submodule ℂ V} (d : a.remaining ≤ rowsIn D) : 3 ≤ finrank ℂ D := by
  have l (x) (m : a.f x = 0) (e : a.S x = 0) : x ∈ D := by
    have t := d (a.keeps₀ p m (fun _ => e)) (a.u a.i₀)
    rwa [vecMul_vecMulVec,D.smul_mem_iff a.nz₀] at t
  have j (x) (m : a.f x = 0) (e : a.R x = 0) : x ∈ D := by
    have t := d (a.keeps₁ p (x := x) ((a.same_kernel p n).le (show x ∈ LinearMap.ker a.f from m))
      (fun _ => e)) (a.u a.i₁)
    rwa [vecMul_vecMulVec,D.smul_mem_iff a.nz₁] at t
  have q : LinearMap.ker a.f ≤ D := by
    intro x e
    obtain ⟨v,t⟩ := a.full (a.R x,0)
    let y := v - (a.f v / a.f r.y) • r.y
    have u : a.f y = 0 := by
      unfold y
      rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ a.nonzero.1,sub_self]
    have b : a.R y = a.R x := by
      unfold y
      rw [map_sub,map_smul,a.base.1,smul_zero,sub_zero];exact congrArg Prod.fst t
    have c : a.S y = 0 := by
      unfold y
      rw [map_sub,map_smul,a.base.2,smul_zero,sub_zero];exact congrArg Prod.snd t
    apply (D.sub_mem_iff_left (l y u c)).mp
    exact j _ (by rw [map_sub,u,LinearMap.mem_ker.mp e,sub_zero]) (by rw [map_sub,b,sub_self])
  exact (ker_size a.nonzero.1).ge.trans (Submodule.finrank_mono q)

theorem cost (p : Augmented r.F r.y) (n : finrank ℂ a.remaining ≤ 5)
    {ι : Type} [Fintype ι] {F : Square ℂ ι} (c : CorrectOn F a.remaining) :
    16 ≤ Fintype.card ι ∧ (5 ≤ finrank ℂ a.remaining → 18 ≤ Fintype.card ι) := by
  have z : a.remaining ≤ columnsIn a.outerPlane := iso_le _ _ _
  have q := a.three_rows p n (pool_contains F _ c)
  obtain ⟨l,t,b,_⟩ := tangent_cost c a.outer_dim.ge z
  have w := output_floor F
  have j := output_ceiling F
  have m := a.four p
  rw [a.outer_dim] at t b
  refine ⟨?_,(plane_costs c a.outer_dim z).1.2.2.1⟩
  by_cases v : 4 ≤ finrank ℂ (pool F)
  · exact (Nat.mul_le_mul_left 4 v).trans (w.trans j)
  have e := b (by omega)
  omega

end Trio

end Rank41.Radial.Quint

#print axioms Rank41.Radial.Quint.Trio.three_rows
#print axioms Rank41.Radial.Quint.Trio.cost
