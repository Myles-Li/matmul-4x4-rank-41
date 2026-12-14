import CrossWalls

/-! # Choosing two roots and a complementary pair of moving roots -/

noncomputable section
namespace Rank41.Radial
open Module Matrix Rank41.Incidence
variable {n : ℕ} (r : Radial n)

open Restriction Pencil


theorem four_spectra (K : End ℂ V) (large : ∀ c, 3 ≤ rk (shiftEnd K c))
    (split : ∀ (c : ℂ) (z v : V), z ≠ 0 → K z = c • z → K v - c • v = z → False) :
    ∃ a b c d : ℂ, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      ¬r.FixedAt b ∧ ¬r.FixedAt c ∧ ¬r.FixedAt d ∧
      K.HasEigenvalue a ∧ K.HasEigenvalue b ∧ K.HasEigenvalue c ∧ K.HasEigenvalue d := by
  let D := fun t => LinearMap.range (shiftEnd K t)
  have dim (t) : 3 ≤ finrank ℂ (D t) := large t
  have diff (a b : ℂ) (z : V) (hz : z ∈ D a) (nz : z ≠ 0) (e : K z = b • z) : a ≠ b := by
    rintro rfl
    obtain ⟨v,hv⟩ := hz
    exact split _ _ _ nz e hv


  have start : ∃ a, K.HasEigenvalue a ∧ ∀ t, K.HasEigenvalue t → a ≠ t → ¬r.FixedAt t := by
    by_cases h : ∃ a, K.HasEigenvalue a ∧ r.FixedAt a
    · obtain ⟨a,p,u⟩ := h
      exact ⟨a,p,fun _ _ n v => n (r.exceptional_unique u v)⟩
    obtain ⟨a,p⟩ := K.exists_eigenvalue
    exact ⟨a,p,fun t x _ u => h ⟨t,x,u⟩⟩
  obtain ⟨a,ha,base⟩ := start
  obtain ⟨b,u,hu,nu,bu⟩ := root_in K (D a) (lt_of_lt_of_le (by decide) (dim a)) (stable_shift K a)
  have bound (U W : Submodule ℂ V) :
      finrank ℂ U + finrank ℂ W ≤ 4 + finrank ℂ (U ⊓ W : Submodule ℂ V) := by
    rw [← Submodule.finrank_sup_add_finrank_inf_eq]
    exact Nat.add_le_add_right ((Submodule.finrank_le _).trans dimV.le) _
  have h : 2 ≤ finrank ℂ (D a ⊓ D b : Submodule ℂ V) := by
    have p := dim a
    have q := dim b
    have t := bound (D a) (D b)
    omega
  obtain ⟨c,v,hv,nv,cv⟩ := root_in K (D a ⊓ D b) (lt_of_lt_of_le (by decide) h)
    (fun z hz => ⟨stable_shift K a z hz.1,stable_shift K b z hz.2⟩)
  have j : 0 < finrank ℂ ((D a ⊓ D b) ⊓ D c : Submodule ℂ V) := by
    have t := bound (D a ⊓ D b) (D c)
    have m := dim c
    omega
  obtain ⟨d,w,hw,nw,dw⟩ := root_in K ((D a ⊓ D b) ⊓ D c) j
    (fun z hz => ⟨⟨stable_shift K a z hz.1.1,stable_shift K b z hz.1.2⟩,stable_shift K c z hz.2⟩)
  have hb : K.HasEigenvalue b := End.hasEigenvalue_of_hasEigenvector (x := u) ⟨End.mem_eigenspace_iff.mpr bu,nu⟩
  have hc : K.HasEigenvalue c := End.hasEigenvalue_of_hasEigenvector (x := v) ⟨End.mem_eigenspace_iff.mpr cv,nv⟩
  have hd : K.HasEigenvalue d := End.hasEigenvalue_of_hasEigenvector (x := w) ⟨End.mem_eigenspace_iff.mpr dw,nw⟩
  have ab := diff _ _ _ hu nu bu
  have ac := diff _ _ _ hv.1 nv cv
  have ad := diff _ _ _ hw.1.1 nw dw
  exact ⟨a,b,c,d,ab,ac,ad,diff _ _ _ hv.2 nv cv,diff _ _ _ hw.1.2 nw dw,
    diff _ _ _ hw.2 nw dw,base _ hb ab,base _ hc ac,base _ hd ad,ha,hb,hc,hd⟩

end Rank41.Radial

#print axioms Rank41.Radial.four_spectra
