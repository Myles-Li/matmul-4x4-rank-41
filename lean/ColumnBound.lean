import ColumnGraph
import ExchangeThree

/-! # Exclusions from two-dimensional exchange -/

noncomputable section
namespace Rank41.Radial
open Module Matrix Rank41.Incidence
variable {n : ℕ} (r : Radial n)


abbrev pivots := (evalCol r.A r.y).prod (evalCol r.N r.y)

theorem pivot_kernel : finrank ℂ (LinearMap.ker r.pivots) = 2 := by
  have su : Function.Surjective r.pivots := by
    rintro ⟨s,t⟩
    refine ⟨s • r.d + t • r.e,?_⟩
    simp [pivots,A,N,add_vecMulVec,smul_vecMulVec,r.g.ad,r.g.nd,r.g.ae,r.g.ne]
  have d := r.pivots.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr su,finrank_top,finrank_prod,finrank_self,
    show finrank ℂ V = 4 by simp [V,V4]] at d
  omega


variable {T : Type} [AddCommGroup T] [Module ℂ T] [FiniteDimensional ℂ T]

theorem first_bound (m : T →ₗ[ℂ] M4 ℂ) (inj : Function.Injective m)
    (res : ∀ x, Respects r.F r.X (m x)) :
    finrank ℂ T ≤ rk ((restrictY r.y).comp m) + 2 := by
  let L := (restrictY r.y).comp m
  let K := LinearMap.ker L
  let a := ((atCol r.v).comp m).domRestrict K
  have eq (x : K) : m x.val = vecMulVec (a x) r.y := recover_outer r.yv x.property
  have sub : LinearMap.range a ≤ LinearMap.ker r.pivots := by
    rintro _ ⟨x,rfl⟩
    change (r.A (vecMulVec (a x) r.y),r.N (vecMulVec (a x) r.y)) = (0,0)
    rw [← eq]
    exact Prod.ext (res x.val _ r.g.ax) (res x.val _ r.g.nx)
  have ja : Function.Injective a := by
    intro x y h
    apply Subtype.ext
    apply inj
    rw [eq x,eq y,h]
  have k := Submodule.finrank_mono sub
  rw [LinearMap.finrank_range_of_inj ja,r.pivot_kernel] at k
  exact L.finrank_range_add_finrank_ker.symm.le.trans (Nat.add_le_add_left k _)

theorem second_bound (m g : T →ₗ[ℂ] M4 ℂ) (inj : Function.Injective m)
    (U : Submodule ℂ (M4 ℂ)) (h : ∀ x, g x = 0 → m x ∈ U) :
    finrank ℂ T ≤ rk g + finrank ℂ U := by
  let K := LinearMap.ker g
  let L := (m.domRestrict K).codRestrict U (fun x => h x.val x.property)
  have j : Function.Injective L := fun _ _ e =>
    Subtype.ext (inj (congrArg (fun v : U => v.val) e))
  have t := LinearMap.finrank_le_finrank_of_injective j
  exact g.finrank_range_add_finrank_ker.symm.le.trans (Nat.add_le_add_left t _)

theorem crossed_limit (m g : T →ₗ[ℂ] M4 ℂ) (inj : Function.Injective m)
    (res : ∀ x, Respects r.F r.X (m x)) {z : perp r.y} (nz : z ≠ 0)
    (kills : ∀ x, m x *ᵥ z.val = 0) (im : ∀ x, vecMul r.y (g x) = 0)
    (e : ∀ x u, m x * g u = m u * g x)
    (U : Submodule ℂ (M4 ℂ)) (h : ∀ x, g x = 0 → m x ∈ U) (large : 7 ≤ finrank ℂ T) :
    finrank ℂ T ≤ 5 + finrank ℂ U ∧
    (8 ≤ finrank ℂ T → finrank ℂ T ≤ 4 + finrank ℂ U) := by
  have a := r.first_bound m inj res
  have b := second_bound m g inj U h
  have t := exchange_matrices m g r.g.toFrame.right_ne nz kills im e (by omega)
  omega

theorem column_limit {k : ℕ} (col : r.HasColumn k)
    (high : n + 7 ≤ 40 + finrank ℂ r.J) :
    40 + finrank ℂ r.J ≤ n + 5 + k ∧
    (n + 8 ≤ 40 + finrank ℂ r.J → 40 + finrank ℂ r.J ≤ n + 4 + k) := by
  obtain ⟨z,u,v,hz,_,al,b⟩ := col
  have a := r.graph_dim z u al
  let U := LinearMap.range (r.firstOf z u)
  have dim : finrank ℂ U = finrank ℂ (r.Γ z u) := LinearMap.finrank_range_of_inj (r.first_inj z u)
  obtain ⟨L,hL⟩ := (send r.F r.X).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr r.xinj)
  let H := L.comp (pack r.F (vecMulVec z.val u))
  have act (x : r.Γ z u) : H (r.firstOf z u x) = r.secondOf z u x := by
    change L (send r.F (r.firstOf z u x) (vecMulVec z.val u)) = _
    rw [r.word_eq]
    exact LinearMap.congr_fun hL _
  suffices out : finrank ℂ U ≤ 5 + finrank ℂ (unseen r.F (vecMulVec z.val u)) ∧
      (8 ≤ finrank ℂ U → finrank ℂ U ≤ 4 + finrank ℂ (unseen r.F (vecMulVec z.val u))) by
    omega
  apply r.crossed_limit U.subtype (H.domRestrict U) U.subtype_injective _ hz
  · rintro ⟨_,x,rfl⟩
    exact kill_z x.val.1
  · rintro ⟨_,x,rfl⟩
    change vecMul r.y (H (r.firstOf z u x)) = 0
    rw [act]
    exact x.val.2.property
  · rintro ⟨_,x,rfl⟩ ⟨_,y,rfl⟩
    change r.firstOf z u x * H (r.firstOf z u y) =
      r.firstOf z u y * H (r.firstOf z u x)
    rw [act,act,r.crosses]
  · rintro ⟨_,x,rfl⟩ hx
    exact r.graph_unseen z u x ((act x).symm.trans hx)
  · omega
  · rintro ⟨_,x,rfl⟩
    exact loses x.val.1

end Rank41.Radial

#print axioms Rank41.Radial.column_limit
