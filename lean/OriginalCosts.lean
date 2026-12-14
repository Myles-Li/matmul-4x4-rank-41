import OutputProject
import ThreeCosts

/-! # Extra cost when the outputs belong to the ambient formula -/

noncomputable section
namespace Rank41.Restriction
open Module Matrix Rank41.Incidence

open CoefficientRankSum RectangularCompletion


variable {ι : Type} [Fintype ι] {F : Square ℂ ι} {D H : Submodule ℂ V}

section
variable [DecidableEq ι]

theorem project_plane (h : Correct F) (n : Fintype.card ι ≤ 40)
    (d : finrank ℂ D = 2) (s : Finset ι) (m : 11 ≤ s.card) (u : s.card ≤ 15) :
    2 ≤ rk (visible F (ann D) s) := by
  obtain ⟨a,b,l,r,e,f⟩ := split_plane (transpose_correct h) d sᶜ
  have v := isolated_dim F.transpose D sᶜ
  have p := isolated_dim F (ann D) s
  rw [double_flip,compl_compl] at e r
  have y := s.card_compl_add_card
  have z := ann_dim D
  rw [d] at v z
  rw [show finrank ℂ (ann D) = 2 by omega] at p
  have x := l.1
  have a4 := l.2.1
  have a5 := l.2.2.1
  have q := l.2.2.2.1
  have w := r.2.2.2.2.1
  omega

theorem project_hyperplane (h : Correct F) (n : Fintype.card ι ≤ 40)
    (d : finrank ℂ D = 3) (s : Finset ι) (m : s.card = 20) :
    1 ≤ rk (visible F (ann D) s) := by
  obtain ⟨a,b,L,R,l,r,_,_,e,f⟩ := two_crops (transpose_correct h) D sᶜ
  rw [double_flip,compl_compl] at e r
  have v := isolated_dim F.transpose D sᶜ
  have p := isolated_dim F (ann D) s
  have y := s.card_compl_add_card
  have z := ann_dim D
  have one : finrank ℂ (ann D) = 1 := by omega
  rw [d] at v
  rw [one] at p
  have q := (three_costs l d (iso_le _ _ _)).2.2.2.1
  have w := on_line r one (iso_le _ _ _)
  rw [Fintype.card_fin] at q w
  omega
end

def OriginalTable (t r : ℕ) :=
    Table t r ∧ (4 ≤ t → 16 ≤ r) ∧ (6 ≤ t → 21 ≤ r)

theorem original_costs {κ : Type} [Fintype κ] {G : Square ℂ κ} {T : Submodule ℂ Mat4}
    (h : Correct F) (n : Fintype.card ι ≤ 40) (e : Inherited F G)
    (c : CorrectOn G T) (d : finrank ℂ D = 2) (col : T ≤ columnsIn D) :
    OriginalTable (finrank ℂ T) (Fintype.card κ) := by
  classical
  obtain ⟨p,q,r⟩ := plane_costs c d col
  obtain ⟨s,m,k⟩ := inherited_rank e
  refine ⟨p,?_,?_⟩
  · intro a
    by_contra! b
    obtain ⟨u,v⟩ := q a b
    have w := p.2.1 a
    have t := project_plane (turn_correct h) n u s (by omega) (by omega)
    omega
  intro a
  by_contra! b
  obtain ⟨u,v⟩ := r a (by omega)
  have w := p.2.2.2.1 a
  have t := project_hyperplane (turn_correct h) n u s (by omega)
  omega

theorem original_split (h : Correct F) (n : Fintype.card ι ≤ 40) (d : finrank ℂ D = 2)
    [DecidableEq ι] (s : Finset ι) :
    ∃ a b : ℕ, OriginalTable (finrank ℂ (isolated F D s)) a ∧
      OriginalTable (finrank ℂ (isolated F.transpose (ann D) sᶜ)) b ∧
      a + rk (visible F.transpose (ann D) sᶜ) = sᶜ.card ∧
      b + rk (visible F D s) = s.card := by
  obtain ⟨a,b,L,R,c,t,u,v,l,r⟩ := two_crops h D s
  have m := ann_dim D
  have x := original_costs h n u c d (iso_le F _ _)
  have y := original_costs (transpose_correct h) n v t
    (show finrank ℂ (ann D) = 2 by omega) (iso_le _ _ _)
  rw [Fintype.card_fin] at x y
  exact ⟨a,b,x,y,l,r⟩

end Rank41.Restriction

#print axioms Rank41.Restriction.original_split
