import PlaneGeometry
import CommonFactor

/-! # Two families of planes that escape every line -/

noncomputable section
namespace Rank41.Plane
open Module Matrix Rank41.Incidence


variable {α : Type} {P Q : α → Sub}

structure Spread (P Q : α → Sub) : Prop where
  two : ∀ i, Two (P i)
  outside : ∀ H : Sub, finrank ℂ H = 3 → ∃ i, ¬ P i ≤ H
  escape : ∀ k L, Line L → L ≤ P k → ∃ i, Q i ≠ Q k ∧ ¬ L ≤ P i

theorem Two.contains {W : Sub} (w : Two W) : ∃ L : Sub, Line L ∧ L ≤ W := by
  have n : W ≠ ⊥ := by
    intro e
    change finrank ℂ W = 2 at w
    rw [e,finrank_bot] at w
    contradiction
  obtain ⟨u,hu,nu⟩ := Submodule.exists_mem_ne_zero_of_ne_bot n
  exact ⟨_,finrank_span_singleton nu,(Submodule.span_singleton_le_iff_mem _ _).mpr hu⟩

theorem Spread.pair [Nonempty α] (s : Spread P Q) : ∃ a b, Disjoint (P a) (P b) := by
  by_contra! meet
  obtain ⟨a⟩ := ‹Nonempty α›
  obtain ⟨W,w,wa⟩ := (s.two a).contains
  obtain ⟨b,_,wb⟩ := s.escape a W w wa
  have ne : P a ≠ P b := fun e => wb (e ▸ wa)
  let U := P a ⊔ P b
  let L := P a ⊓ P b
  have dim : finrank ℂ U = 3 := meet_three (s.two a) (s.two b) ne (meet a b)
  have l : Line L := meet_line (s.two a) (s.two b) ne (meet a b)
  have key (i) (hi : ¬ P i ≤ U) : P i ⊓ U = L := by
    obtain ⟨x,d⟩ := meet_outside (s.two i) hi (meet i a) le_sup_left
    obtain ⟨y,_⟩ := meet_outside (s.two i) hi (meet i b) le_sup_right
    exact l.unique (le_inf (by rw [← x]; exact inf_le_right)
      (by rw [← y]; exact inf_le_right)) d.ne
  obtain ⟨c,hc⟩ := s.outside U dim
  obtain ⟨i,_,hi⟩ := s.escape a L l inf_le_left
  apply hi
  by_cases u : P i ≤ U
  · have sub : P c ⊓ P i ≤ L := (inf_le_inf_left _ u).trans (key c hc).le
    exact (l.unique sub (meet_ne (meet c i))).symm.le.trans inf_le_right
  · exact (key i u).symm.le.trans inf_le_left

def Tied (P Q : α → Sub) := ∀ i j, Disjoint (P i) (P j) → Q i = Q j

variable {a b c d : α}

theorem Spread.split (s : Spread P Q) (f : Tied P Q)
    (ab : Disjoint (P a) (P b)) (i : α) (hi : Q i ≠ Q a) :
    Cuts (P a) (P b) (P i) :=
  cuts (s.two a) (s.two b) (s.two i) ab (fun e => hi (f i a e))
    (fun e => hi ((f i b e).trans (f a b ab).symm))

theorem Spread.next_pair (s : Spread P Q) (f : Tied P Q)
    (ab : Disjoint (P a) (P b)) : ∃ c d, Q c ≠ Q a ∧ Disjoint (P c) (P d) := by
  by_contra! non
  let T := { i : α // Q i ≠ Q a }
  have spl (i : T) := s.split f ab i.val i.property
  have rel (i j : T) := (spl i).shared (spl j) ab (non i.val j.val i.property)
  obtain ⟨W,w,wa⟩ := (s.two a).contains
  obtain ⟨k,hk,_⟩ := s.escape a W w wa
  let t : T := ⟨k,hk⟩
  rcases common_coordinate (fun i : T => P i.val ⊓ P a) (fun i : T => P i.val ⊓ P b)
      rel with l | r
  · obtain ⟨i,hi,m⟩ := s.escape a _ (spl t).a inf_le_right
    apply m
    exact (l t ⟨i,hi⟩).le.trans inf_le_left
  · obtain ⟨i,hi,m⟩ := s.escape b _ (spl t).b inf_le_right
    have n : Q i ≠ Q a := fun u => hi (u.trans (f a b ab))
    exact m ((r t ⟨i,n⟩).le.trans inf_le_left)

end Rank41.Plane

#print axioms Rank41.Plane.Spread.pair
#print axioms Rank41.Plane.Spread.next_pair
