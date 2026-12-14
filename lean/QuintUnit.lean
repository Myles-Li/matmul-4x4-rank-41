import QuintIntersection

/-! # An unseen active coordinate gives a forbidden unit vector at equality -/

noncomputable section
namespace Rank41.Radial.Quint
open Module Matrix Rank41.Incidence Restriction Pencil
open CoefficientRankSum RectangularCompletion

variable {r s : Radial 40}

open Twv


theorem missing {C : Mat4} {i} (n : i ∉ r.I) (z : weight r C i = 0) :
    Pi.single i 1 ∈ residual r C := by
  refine orth_iff.mpr ⟨(Rank41.off_iff _ _).mpr (r.off_single n),?_⟩
  rintro _ ⟨x,rfl⟩
  rw [single_dotProduct,weighted_eq,z,zero_mul,one_mul]

theorem Case.forbidden (a : Case r s) (o : Outside (outputWalls r.F) r.y)
    {i} (n : i ∉ r.I) : Pi.single i 1 ∉ relations r := by
  intro m
  obtain ⟨v,p,q,j⟩ := outside_output o a.broad i
  apply j
  apply dot_tests
  intro b
  have z : diag r.F r.X (weight r (vecMulVec v b)) ⬝ᵥ (Pi.single i 1 : Words 40) = 0 :=
    LinearMap.congr_fun (LinearMap.mem_ker.mp (invisible_test p q b).2) ⟨_,m⟩
  rw [dotProduct_single,mul_one] at z
  change r.F.left i r.X * pairing (r.F.output i) (vecMulVec v b) = 0 at z
  rw [pairing_outer,dotProduct_mulVec] at z
  rw [dotProduct_comm]
  exact (mul_eq_zero.mp z).resolve_left (r.active_nonzero i n)

theorem Case.residual_dim (a : Case r s) (C : Mat4) :
    finrank ℂ (LinearMap.range (weighted r C)) + finrank ℂ (residual r C) = 38 := by
  apply orth_size a.chosen.two
  rintro _ ⟨x,rfl⟩
  apply (Rank41.off_iff _ _).mpr
  intro i h
  rw [weighted_eq,(Rank41.off_iff _ _).mp (shifted_off a.front.cov x) i h,mul_zero]

theorem Located.recover {D E : Code} {I : Finset (Fin 40)} (d : Located D Iᶜ)
    (e : Located E I) {i} (n : i ∉ I) (m : Pi.single i 1 ∈ D ⊔ E) :
    Pi.single i 1 ∈ D := by
  obtain ⟨x,p,y,q,h⟩ := Submodule.mem_sup.mp m
  have z : y = 0 := by
    funext j
    by_cases t : j ∈ I
    · have u := congrFun h j
      rw [Pi.add_apply,d x p j (by simpa using t),zero_add,Pi.single_eq_of_ne
        (show j ≠ i from fun g => n (g ▸ t))] at u
      exact u
    exact e _ q _ t
  rw [z,add_zero] at h
  exact h ▸ p

theorem saturation {b k u e t j : ℕ} (a : 6 ≤ b) (c : 2 * k ≤ b)
    (d : u + k = 8 + b) (g : 1 ≤ e) (p : u + e ≤ t) (l : 26 ≤ j)
    (w : j + t = 38) : b ≤ 2 * k ∧ t ≤ u + e ∧ j ≤ 26 := by omega

end Rank41.Radial.Quint

#print axioms Rank41.Radial.Quint.Case.forbidden
#print axioms Rank41.Radial.Quint.Located.recover
#print axioms Rank41.Radial.Quint.saturation
