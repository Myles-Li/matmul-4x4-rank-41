import ExchangeFiber
import ColumnBound

/-! # The physical support obstruction for seven independent lifts -/

noncomputable section
namespace Rank41.Radial
open Module Matrix Rank41.Incidence
variable {n : ℕ} (r : Radial n)

open Restriction Pencil


abbrev Regular := Pencil.Outside (walls r.F) r.y

theorem support_kernel {A : Type} [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    (o : r.Regular) (size : n ≤ 40) (s : Finset (Fin n))
    (m g : A →ₗ[ℂ] Mat4) (inj : Function.Injective m) (res : ∀ x, Respects r.F r.X (m x))
    {z : perp r.y} (nz : z ≠ 0) (kills : ∀ x, m x *ᵥ z.val = 0)
    (im : ∀ x, vecMul r.y (g x) = 0) (e : ∀ x y, m x * g y = m y * g x)
    (b : 2 ≤ finrank ℂ (fiber (freeInputs r.F s) z.val))
    (land : ∀ x, g x ∈ freeInputs r.F s)
    (k : ∀ x, g x = 0 → ∀ i ∉ s, r.F.left i (m x) = 0)
    (high : 7 ≤ finrank ℂ A) : n = 40 ∧ finrank ℂ A = 7 ∧ Thirty := by
  have a := r.first_bound m inj res
  have f := exchange_fiber m g r.g.toFrame.right_ne nz kills im e (by omega) land
  have j : Function.Injective (trMat.comp m) := fun _ _ h => inj (Matrix.transpose_injective h)
  have sub (x) (h : g x = 0) : (trMat.comp m) x ∈ opposite r.F s := by
    rw [opposite,other,isolated_iff]
    refine ⟨kill_ground r.F s r.correct (k x h),?_⟩
    intro i hi
    exact k x h i (Finset.mem_compl.mp hi)
  have l := second_bound _ _ j _ sub
  have zv : z.val ≠ 0 := fun u => nz (Subtype.ext u)
  have hi : 6 ≤ finrank ℂ (opposite r.F s) + finrank ℂ (fiber (freeInputs r.F s) z.val) := by
    exact (show ∀ a b c d : ℕ, 7 ≤ a → a ≤ c + b → c ≤ d+1 → 6 ≤ b+d
      by intros; omega) _ _ _ _ high l f.1
  have edge (le : ground r.F s ⊓ perp r.y ≤ ray z.val) :
      7 ≤ finrank ℂ (opposite r.F s) + finrank ℂ (fiber (freeInputs r.F s) z.val) := by
    have r0 := ray_rank g zv land (fun x v => le ⟨all_columns _ (land x) v,hitsY (im x) v⟩)
    exact high.trans (l.trans ((Nat.add_le_add_right r0 _).trans (Nat.add_comm _ _).le))
  obtain ⟨eq,cost,h⟩ := support_limit r.correct (by simpa using size) s o zv z.property b hi edge
  rw [Fintype.card_fin] at eq
  exact ⟨eq,(show ∀ m a k r t : ℕ, 7 ≤ m → m ≤ a+2 → m ≤ r+k → k+t = 6 →
    (6 ≤ a → r ≤ t) → m = 7 by intros; omega) _ _ _ _ _ high a l cost f.2,h⟩

end Rank41.Radial

#print axioms Rank41.Radial.support_kernel
