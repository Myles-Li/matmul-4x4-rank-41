import Spread

/-! # A crossed pair forces a common opposite plane -/

noncomputable section
namespace Rank41.Plane
open Module Matrix Rank41.Incidence


variable {α : Type} {P Q : α → Sub} {a b c d i j : α}

theorem opposite_meet (s : Spread P Q) (f : Tied P Q) (g : Tied Q P)
    (ab : Disjoint (P a) (P b)) (k : α) : ¬ Disjoint (Q a) (Q k) := by
  intro sep
  have sb : Disjoint (Q b) (Q k) := (f a b ab) ▸ sep
  exact disjoint_if_ne (s.two a) ab ((g a k sep).trans (g b k sb).symm)

private theorem two_crosses {x y z w A B C D : Sub}
    (ac : A ≠ C) (bd : B ≠ D) (p : x = A ∨ y = B) (q : x = C ∨ y = D)
    (r : z = A ∨ w = B) (t : z = C ∨ w = D) (m : x = z ∨ y = w) :
    x = z ∧ y = w := by grind

theorem cross_match (s : Spread P Q) (f : Tied P Q) (ab : Disjoint (P a) (P b))
    (cd : Disjoint (P c) (P d)) (ca : Q c ≠ Q a)
    (ia : Q i ≠ Q a) (ic : Q i ≠ Q c) (ja : Q j ≠ Q a) (jc : Q j ≠ Q c)
    (m : ¬ Disjoint (P i) (P j)) : P i = P j := by
  have u := s.split f ab c ca
  have v := s.split f ab d (fun e => ca ((f c d cd).trans e))
  have r := s.split f ab i ia
  have t := s.split f ab j ja
  have diff (H : Sub) (l : Line (P c ⊓ H)) : P c ⊓ H ≠ P d ⊓ H := by
    intro e
    apply l.ne
    apply le_bot_iff.mp
    rw [← disjoint_iff.mp cd]
    exact le_inf inf_le_left (e.le.trans inf_le_left)
  have res := two_crosses (diff _ u.a) (diff _ u.b)
    (r.shared u ab (fun h => ic (f i c h)))
    (r.shared v ab (fun h => ic ((f i d h).trans (f c d cd).symm)))
    (t.shared u ab (fun h => jc (f j c h)))
    (t.shared v ab (fun h => jc ((f j d h).trans (f c d cd).symm)))
    (r.shared t ab m)
  exact r.spans.symm.trans ((congrArg₂ (· ⊔ ·) res.1 res.2).trans t.spans)

theorem incompatible [Nonempty α] (s : Spread P Q) (t : Spread Q P)
    (f : Tied P Q) (g : Tied Q P) : False := by
  obtain ⟨a,b,ab⟩ := s.pair
  obtain ⟨c,d,ca,cd⟩ := s.next_pair f ab
  obtain ⟨j,k,jk⟩ := t.pair
  have u := opposite_meet s f g ab
  have v := opposite_meet s f g cd
  have l := meet_line (t.two a) (t.two c) ca.symm (u c)
  have ja : Q j ≠ Q a := fun e => u k (e ▸ jk)
  have jc : Q j ≠ Q c := fun e => v k (e ▸ jk)
  have key (i) (ia : Q i ≠ Q a) (ic : Q i ≠ Q c) : P i = P j := by
    apply cross_match s f ab cd ca ia ic ja jc
    intro sep
    have o : Disjoint (P i) (P k) := (g j k jk) ▸ sep
    exact disjoint_if_ne (t.two j) jk ((f i j sep).symm.trans (f i k o))
  have none (z) (hz : P z = P j) (sub : Q a ⊓ Q c ≤ Q z) : False := by
    obtain ⟨i,ni,hi⟩ := t.escape z _ l sub
    exact ni ((key i (fun e => hi (e.symm ▸ inf_le_left))
      (fun e => hi (e.symm ▸ inf_le_right))).trans hz.symm)
  have r := cuts (t.two j) (t.two k) (t.two a) jk (u j) (u k)
  have w := cuts (t.two j) (t.two k) (t.two c) jk (v j) (v k)
  rcases r.shared w jk (u c) with h | h
  · apply none j rfl
    exact (l.unique (le_inf inf_le_left (h.le.trans inf_le_left)) r.a.ne).symm.le.trans inf_le_right
  · apply none k (g j k jk).symm
    exact (l.unique (le_inf inf_le_left (h.le.trans inf_le_left)) r.b.ne).symm.le.trans inf_le_right

end Rank41.Plane

#print axioms Rank41.Plane.incompatible
