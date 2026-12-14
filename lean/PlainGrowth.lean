import PlainPartial

/-! # Growth of the common kernel under a suitable restriction -/

noncomputable section
namespace Rank41.Twv
open Module Matrix Rank41.Incidence Rank41.Radial
open Pencil Restriction CoefficientRankSum RectangularCompletion

namespace Pencil2
variable {X E Z D : Type}
    [AddCommGroup X] [Module ℂ X]
    [AddCommGroup E] [Module ℂ E]
    [AddCommGroup Z] [Module ℂ Z]
    [AddCommGroup D] [Module ℂ D]

theorem sum_cap [FiniteDimensional ℂ Z] {ι : Type} (P : ι → Submodule ℂ Z)
    (Y : Submodule ℂ Z) (t : ℕ) (inc : ∀ i, Y ≤ P i) (lim : ∀ i, finrank ℂ (P i) ≤ t)
    (s : Finset ι) :
    finrank ℂ (Y ⊔ s.sup P : Submodule ℂ Z) + s.card * finrank ℂ Y ≤
      finrank ℂ Y + s.card * t := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sup_empty,sup_bot_eq]; simp
  | @insert i s n ih =>
    rw [Finset.sup_insert,Finset.card_insert_of_notMem n,sup_left_comm,
      Nat.add_mul,Nat.add_mul,one_mul,one_mul]
    have h := Submodule.finrank_sup_add_finrank_inf_eq (P i) (Y ⊔ s.sup P)
    have k := Submodule.finrank_mono (le_inf (inc i) (le_sup_left (a := Y) (b := s.sup P)))
    have l := lim i
    omega

namespace System
variable (s : System X E Z D)

theorem cover_spread {ι : Type} [Fintype ι] (a : Module.Basis ι ℂ D)
    (sur : Function.Surjective s.R) :
    spreadOf s.F ⊤ ≤ s.Y ⊔ Finset.univ.sup (fun i => (s.cut (a.coord i)).Y) := by
  apply spread_le
  intro x _ e
  choose u hu using fun i => sur (strip (a.coord i) (s.R x (a i)))
  have v : x - ∑ i, u i ∈ s.W := by
    rw [W,LinearMap.mem_ker,map_sub,map_sum]
    simp_rw [hu]
    exact sub_eq_zero.mpr (split_map a (s.R x)).symm
  have p : s.F x e - ∑ i, s.F (u i) e ∈ s.Y := by
    have k : s.F (x - ∑ i, u i) e ∈ s.Y := spread_mem v e
    rwa [map_sub,map_sum,LinearMap.sub_apply,LinearMap.sum_apply] at k
  refine Submodule.mem_sup.mpr ⟨_,p,_,?_,sub_add_cancel _ _⟩
  apply Submodule.sum_mem
  intro i m
  have l : (s.cut (a.coord i)).Y ≤
      Finset.univ.sup (fun j => (s.cut (a.coord j)).Y) :=
    Finset.le_sup (f := fun j => (s.cut (a.coord j)).Y) m
  exact l (spread_mem (s.present (hu i)) e)

theorem growth [FiniteDimensional ℂ D] [FiniteDimensional ℂ E] [FiniteDimensional ℂ Z]
    (l : s.q = finrank ℂ D * 2) {t : ℕ}
    (h : finrank ℂ s.Y + finrank ℂ D * t < 12 + finrank ℂ D * finrank ℂ s.Y) :
    ∃ b : D →ₗ[ℂ] ℂ, b ≠ 0 ∧ t < finrank ℂ (s.cut b).Y := by
  by_contra! m
  let a := finBasis ℂ D
  have k := sum_cap (fun i => (s.cut (a.coord i)).Y) s.Y t (fun _ => s.more _)
    (fun i => m _ (coord_ne a i)) Finset.univ
  rw [Finset.card_univ,Fintype.card_fin] at k
  exact h.not_ge ((Nat.add_le_add_right
    (s.enough.trans (Submodule.finrank_mono (s.cover_spread a (s.surj l)))) _).trans k)

end System

end Pencil2

end Rank41.Twv

#print axioms Rank41.Twv.Pencil2.System.growth
