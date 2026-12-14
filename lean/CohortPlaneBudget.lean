import CohortPlaneRank

/-! # A support bound from the quotient by physical words -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r} 
open CoefficientRankSum RectangularCompletion
open scoped Classical


def native (r : Radial 40) (s : Finset (Fin 40)) := supportedOff (sᶜ ∪ r.I)

def classes (r : Radial 40) (s : Finset (Fin 40)) :=
  (native r s).map (Slc.project r.F r.i r.j)

variable {s : Finset (Fin 40)}

theorem native_dim (p : r.I ⊆ s) (two : r.I.card = 2) :
    finrank ℂ (native r s) + 2 = s.card := by
  have l : Disjoint sᶜ r.I := Finset.disjoint_left.mpr fun _ h k => Finset.mem_compl.mp h (p k)
  have a := dim_off (sᶜ ∪ r.I)
  rw [Finset.card_union_of_disjoint l,two] at a
  have b := s.card_compl_add_card
  unfold native
  omega

theorem physically_supported (two : r.I.card = 2) :
    (freeInputs r.F sᶜ).map (Slc.record r.F r.i r.j) ≤
      native r s ⊓ LinearMap.ker (Slc.project r.F r.i r.j) := by
  rintro _ ⟨B,k,rfl⟩
  refine ⟨(Rank41.off_iff _ _).mpr ?_,Submodule.Quotient.mk_eq_zero _ |>.mpr ⟨B,rfl⟩⟩
  intro i l
  change ev r.F r.i r.j B i = 0
  rw [ev]
  split
  · rfl
  next u =>
    refine k i ((Finset.mem_union.mp l).resolve_right ?_)
    have a := Finset.eq_of_subset_of_card_le r.ij_subset (r.ij_size.symm ▸ two.le)
    rw [← a]
    simpa using u

theorem classes_budget (p : r.I ⊆ s) (two : r.I.card = 2) (v : 14 ≤ finrank ℂ (classes r s)) :
    Budget r.F s := by
  have h := Submodule.finrank_mono (physically_supported (s := s) two)
  rw [mono_dim _ (Slc.record_inj r)] at h
  have t := Twv.balance (native r s) (Slc.project r.F r.i r.j)
  have l := native_dim p two
  unfold classes at v
  exact (show ∀ a b c d e : ℕ, a ≤ b → c+b=d → d+2=e → 14≤c → 16+a≤e by
    intros;omega) _ _ _ _ _ h t l v

end Rank41.Ten

#print axioms Rank41.Ten.classes_budget
