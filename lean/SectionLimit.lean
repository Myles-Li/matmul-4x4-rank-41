import SectionCounts

/-! # An obstruction for a column-preserving pair on a fixed support -/

noncomputable section
namespace Rank41.Restriction
open Module Matrix Rank41.Incidence

open CoefficientRankSum RectangularCompletion


variable {ι : Type} [Fintype ι] {F : Square ℂ ι} {D H : Submodule ℂ V}

variable [DecidableEq ι] 

abbrev other (F : Square ℂ ι) (D : Submodule ℂ V) (s : Finset ι) :=
  isolated F.transpose (ann D) sᶜ

theorem dim_other (F : Square ℂ ι) (D : Submodule ℂ V) (s : Finset ι) :
    finrank ℂ (other F D s) + 4 * finrank ℂ D ≤ 16 := by
  have b := isolated_dim F.transpose (ann D) sᶜ
  have a := ann_dim D
  unfold other
  omega

theorem no_plane (h : Correct F) (n : Fintype.card ι ≤ 40)
    (d : finrank ℂ D = 2) (s : Finset ι) {e : ℕ} (lo : 2 ≤ e) (hi : e ≤ 4)
    (t : 2*e ≤ finrank ℂ (isolated F D s))
    (k : 7 ≤ finrank ℂ (other F D s) + e) : False := by
  obtain ⟨a,b,l,r,u,v⟩ := original_split h n d s
  have x := isolated_dim F D s
  have y := isolated_dim F.transpose (ann D) sᶜ
  have g := s.card_compl_add_card
  have p := ann_dim D
  rw [d] at x p
  rw [show finrank ℂ (ann D) = 2 by omega] at y
  have q := plane_count l r lo hi (by omega) (by omega) t k
  omega

def Thirty : Prop :=
  ∃ (G : Square ℂ (Fin 30)) (D : Submodule ℂ V),
    finrank ℂ D = 3 ∧ CorrectOn G (columnsIn D)

theorem third_info (h : Correct F) (n : Fintype.card ι ≤ 40) (s : Finset ι)
    (d : finrank ℂ (ground F s) = 3) (p : finrank ℂ D = 2) (l : D ≤ ground F s)
    {e : ℕ} (lo : 2 ≤ e) (hi : e ≤ 4)
    (t : 2*e ≤ finrank ℂ (sectionAt (freeInputs F s) D))
    (k : 6 ≤ finrank ℂ (other F (ground F s) s) + e) :
    Fintype.card ι = 40 ∧ finrank ℂ (other F (ground F s) s) + e = 6 ∧ Thirty := by
  obtain ⟨a,b,L,R,c,f,i,_,u,v⟩ := two_crops h (ground F s) s
  have x := isolated_dim F (ground F s) s
  have y := isolated_dim F.transpose (ann (ground F s)) sᶜ
  have g := s.card_compl_add_card
  have r := ann_dim (ground F s)
  rw [d] at r
  have one : finrank ℂ (ann (ground F s)) = 1 := Nat.add_left_cancel (show 3 + _ = 3 + 1 from r)
  have cost := three_costs c d (iso_le _ _ _)
  have cost' := on_line f one (iso_le _ _ _)
  rw [iso_ground] at x cost c
  rw [d] at x
  rw [one] at y
  rw [Fintype.card_fin] at cost cost'
  have lt : finrank ℂ D < finrank ℂ (carrier (freeInputs F s)) := by change finrank ℂ D < finrank ℂ (ground F s); rw [p,d]; decide
  obtain ⟨j,j4,extra⟩ := plus_four h n c i p lt
  rw [Fintype.card_fin] at j4
  have cap : finrank ℂ (freeInputs F s) ≤ 12 := by omega
  have exc := third_count (N := Fintype.card ι) cost cost' lo hi cap (by omega) t k
    (section_strict lt) (section_floor _ p d l) j4 extra
    (fun z => by have q := few_labels h n p s (section_full p z); omega) (by omega) n
  obtain ⟨eq,e4,f12,a2,rfl⟩ := exc
  have full := Submodule.eq_of_le_of_finrank_le (all_columns (freeInputs F s))
    (by rw [columns_dim,f12]; exact (show 4*finrank ℂ (ground F s) ≤ 12 by omega))
  rw [full] at c
  exact ⟨eq,by unfold other; omega,L,_,d,c⟩

end Rank41.Restriction

#print axioms Rank41.Restriction.no_plane
#print axioms Rank41.Restriction.third_info
