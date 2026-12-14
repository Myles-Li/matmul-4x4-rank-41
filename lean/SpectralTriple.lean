import NoJordan

/-! # Finding three distinct eigenvalues without choosing a Jordan basis -/

noncomputable section
namespace Rank41.Radial
open Module Matrix Rank41.Incidence
variable {n : ℕ} (r : Radial n)


variable {K : End ℂ V} {c : ℂ}

theorem root_in (K : End ℂ V) (D : Submodule ℂ V) (ne : 0 < finrank ℂ D)
    (stable : ∀ z ∈ D, K z ∈ D) : ∃ t : ℂ, ∃ z ∈ D, z ≠ 0 ∧ K z = t • z := by
  let L : End ℂ D := K.restrict stable
  let : Nontrivial D := finrank_pos_iff.mp ne
  obtain ⟨t,ht⟩ := L.exists_eigenvalue
  obtain ⟨x,hx⟩ := ht.exists_hasEigenvector
  exact ⟨t,x.val,x.property,fun e => hx.2 (Subtype.ext e),
    congrArg Subtype.val hx.apply_eq_smul⟩

theorem stable_shift (K : End ℂ V) (c : ℂ) (z : V)
    (h : z ∈ LinearMap.range (shiftEnd K c)) : K z ∈ LinearMap.range (shiftEnd K c) := by
  obtain ⟨u,rfl⟩ := h
  refine ⟨K u,?_⟩
  change K (K u) - c • K u = K (K u - c • u)
  rw [map_sub,map_smul]

theorem split_roots (K : End ℂ V) (large : ∀ c, 3 ≤ rk (shiftEnd K c))
    (split : ∀ (c : ℂ) (z v : V), z ≠ 0 → K z = c • z → K v - c • v = z → False) :
    ∃ a b c : ℂ, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ K.HasEigenvalue a ∧ K.HasEigenvalue b ∧
      K.HasEigenvalue c := by
  let D := fun t => LinearMap.range (shiftEnd K t)
  have dim (t) : 3 ≤ finrank ℂ (D t) := large t
  have diff (a b : ℂ) (z : V) (hz : z ∈ D a) (nz : z ≠ 0) (e : K z = b • z) : a ≠ b := by
    rintro rfl
    obtain ⟨v,hv⟩ := hz
    exact split _ _ _ nz e hv

  obtain ⟨a,ha⟩ := K.exists_eigenvalue
  obtain ⟨b,u,hu,nu,bu⟩ := root_in K (D a) (lt_of_lt_of_le (by decide) (dim a)) (stable_shift K a)
  have h : 0 < finrank ℂ (D a ⊓ D b : Submodule ℂ V) := by
    have e := Submodule.finrank_sup_add_finrank_inf_eq (D a) (D b)
    have l := (Submodule.finrank_le (D a ⊔ D b : Submodule ℂ V)).trans dimV.le
    have z := dim a
    have w := dim b
    omega
  obtain ⟨c,v,hv,nv,cv⟩ := root_in K (D a ⊓ D b) h (fun z hz =>
    ⟨stable_shift K a z hz.1,stable_shift K b z hz.2⟩)
  exact ⟨a,b,c,diff _ _ _ hu nu bu,diff _ _ _ hv.1 nv cv,diff _ _ _ hv.2 nv cv,ha,
    End.hasEigenvalue_of_hasEigenvector (x := u) ⟨End.mem_eigenspace_iff.mpr bu,nu⟩,
    End.hasEigenvalue_of_hasEigenvector (x := v) ⟨End.mem_eigenspace_iff.mpr cv,nv⟩⟩

theorem quadratic_two {a b c u v w : ℂ} (p : a ≠ b) (q : a ≠ c) (s : b ≠ c)
    (ha : (u-a)*(v-a)-w = 0) (hb : (u-b)*(v-b)-w = 0) (hc : (u-c)*(v-c)-w = 0) : False := by
  apply s
  have m : (a-b)*(a+b-u-v) = 0 := by linear_combination ha - hb
  have n : (a-c)*(a+c-u-v) = 0 := by linear_combination ha - hc
  linear_combination (mul_eq_zero.mp m).resolve_left (sub_ne_zero.mpr p) -
    (mul_eq_zero.mp n).resolve_left (sub_ne_zero.mpr q)

end Rank41.Radial

#print axioms Rank41.Radial.split_roots
