import ColPacket

/-! # A nonzero row on the column kernel -/

noncomputable section
namespace Rank41.Column
open Module Matrix Rank41.Incidence

open Restriction Pencil Radial

variable {ι X : Type} [Fintype ι] [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
variable {x R : X →ₗ[ℂ] V} {A : X →ₗ[ℂ] ι → ℂ} {W : (ι → ℂ) →ₗ[ℂ] Mat4}


theorem line_dim {h : V} (nh : h ≠ 0) : finrank ℂ (rowLine h) = 4 := by
  have inj : Function.Injective (colOuter h) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro a e
    exact (vecMulVec_eq_zero.mp e).resolve_right nh
  exact (LinearMap.finrank_range_of_inj inj).trans dimV

namespace Packet
variable (q : Packet x R A W)
include q

theorem seven {u : X} (nu : R u ≠ 0) (sz : Fintype.card ι ≤ 7) :
    Fintype.card ι = 7 ∧ LinearMap.range W ≤ rowLine (R u) := by
  obtain ⟨v,h⟩ := normalized_dot nu
  have e := (dotProduct_comm _ _).trans h
  have y := q.single_row nu e (.inl sz)
  let S := (rowLine (R u)).comap W
  have m (a b : X) : A a * A b ∈ S := by
    change W _ ∈ rowLine (R u)
    rw [q.polar,y a,y b,vecMulVec_smul,vecMulVec_smul]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (rowLine_mem _ _))
      (Submodule.smul_mem _ _ (rowLine_mem _ _))
  let t := dotLeft v ∘ₗ R
  have d := eval_cost A x (fun a k => (q.lost nu a k).1) t _ S m (q.component v)
    u (e.trans_ne one_ne_zero)
  have a := drop_one x t
  have k := q.size
  have l := Submodule.finrank_le S
  rw [finrank_pi] at l
  have eq : S = ⊤ := Submodule.eq_top_of_finrank_eq (by rw [finrank_pi];omega)
  refine ⟨by omega,?_⟩
  rintro _ ⟨m,rfl⟩
  exact (show m ∈ S by rw [eq];trivial)

theorem decompose {u : X} (nu : R u ≠ 0) (z : x u = 0) (sz : Fintype.card ι ≤ 10) :
    (ker : ∀ a, x a = 0 → R a = 0 → A a = 0) →
    ∃ B : V →ₗ[ℂ] ι → ℂ, (∀ y v, W (B y * B v) = 0) ∧
      (∀ y, W (A u * B y) = vecMulVec y (R u)) ∧ W (A u * A u) = 0 ∧
      (∀ i, (∀ y, B y i = 0) → A u i ≠ 0) := by
  obtain ⟨v,h⟩ := normalized_dot nu
  have e := (dotProduct_comm _ _).trans h
  have y := q.single_row nu e (.inr ⟨sz,z⟩)
  intro ker
  obtain ⟨f,hf⟩ := x.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr q.onto)
  let t := dotLeft v ∘ₗ R
  let g := f - (t.comp f).smulRight u
  have gx (a) : x (g a) = a := by
    change x (f a - t (f a) • u) = _
    rw [map_sub,map_smul,z,smul_zero,sub_zero]
    exact LinearMap.congr_fun hf a
  have gr (a) : R (g a) = 0 := by
    change R (f a - t (f a) • u) = _
    rw [map_sub,map_smul,sub_eq_zero]
    exact y (f a)
  refine ⟨A.comp g,fun a b => ?_,fun a => ?_,?_,?_⟩
  · simp only [LinearMap.comp_apply,q.polar,gr,vecMulVec_zero,add_zero]
  · simp only [LinearMap.comp_apply,q.polar,gx,gr,vecMulVec_zero,zero_add]
  · rw [q.polar,z,zero_vecMulVec,zero_add]
  intro i hi zu
  obtain ⟨a,ha⟩ := q.live i
  have k : A (a - g (x a) - t a • u) = 0 := by
    apply ker
    · rw [map_sub,map_sub,gx,map_smul,z,smul_zero,sub_self,sub_self]
    rw [map_sub,map_sub,gr,sub_zero,map_smul,sub_eq_zero]
    exact y a
  exact ha (by simpa [show A (g (x a)) i = 0 from hi _,zu] using congrFun k i)

end Packet

end Rank41.Column

#print axioms Rank41.Column.Packet.seven
#print axioms Rank41.Column.Packet.decompose
