import MatrixSupports

/-! # Intersections of two-planes in four dimensions -/

noncomputable section
namespace Rank41.Plane
open Module Matrix Rank41.Incidence


abbrev Sub := Submodule ℂ V

def Line (P : Sub) := finrank ℂ P = 1
def Two (P : Sub) := finrank ℂ P = 2

variable {P Q R S U : Sub}

theorem meet_ne (h : ¬ Disjoint P Q) : P ⊓ Q ≠ ⊥ :=
  fun e => h (disjoint_iff.mpr e)

theorem nonzero_dim (h : P ≠ ⊥) : 0 < finrank ℂ P :=
  Nat.pos_of_ne_zero (fun z => h (Submodule.finrank_eq_zero.mp z))

theorem Line.ne (p : Line P) : P ≠ ⊥ := by
  intro e
  have a : finrank ℂ P = 1 := p
  rw [e,finrank_bot] at a
  contradiction

theorem Line.unique (p : Line P) (h : Q ≤ P) (ne : Q ≠ ⊥) : Q = P :=
  Submodule.eq_of_le_of_finrank_le h (by
    change finrank ℂ P = 1 at p
    rw [p]
    exact nonzero_dim ne)

theorem meet_outside (p : Two P) (no : ¬ P ≤ U) (m : ¬ Disjoint P Q) (sub : Q ≤ U) :
    P ⊓ Q = P ⊓ U ∧ Line (P ⊓ U) := by
  have lt : P ⊓ U < P := lt_of_le_of_ne inf_le_left (fun e => no (inf_eq_left.mp e))
  have ub := Submodule.finrank_lt_finrank_of_lt lt
  have ne := meet_ne m
  have le : P ⊓ Q ≤ P ⊓ U := inf_le_inf_left _ sub
  have lo := (nonzero_dim ne).trans_le (Submodule.finrank_mono le)
  have one : Line (P ⊓ U) := by
    unfold Line
    rw [show finrank ℂ P = 2 from p] at ub
    exact le_antisymm (Nat.le_of_lt_succ ub) lo
  exact ⟨one.unique le ne,one⟩

theorem meet_line (p : Two P) (q : Two Q) (ne : P ≠ Q)
    (m : ¬ Disjoint P Q) : Line (P ⊓ Q) := by
  have no : ¬ P ≤ Q := fun h => ne (Submodule.eq_of_le_of_finrank_le h
    ((show finrank ℂ Q = 2 from q).trans (show finrank ℂ P = 2 from p).symm).le)
  exact (meet_outside p no m le_rfl).2

theorem meet_three (p : Two P) (q : Two Q) (ne : P ≠ Q)
    (m : ¬ Disjoint P Q) : finrank ℂ (P ⊔ Q : Sub) = 3 := by
  have a := Submodule.finrank_sup_add_finrank_inf_eq P Q
  rw [show finrank ℂ (P ⊓ Q : Sub) = 1 from meet_line p q ne m,
    show finrank ℂ P = 2 from p,show finrank ℂ Q = 2 from q] at a
  exact Nat.succ.inj a

theorem disjoint_if_ne (p : Two P) (h : Disjoint P Q) : P ≠ Q := by
  intro e
  have eq : P = ⊥ := by simpa [← e] using h
  have a : finrank ℂ P = 2 := p
  rw [eq,finrank_bot] at a
  contradiction

structure Cuts (P Q R : Sub) : Prop where
  a : Line (R ⊓ P)
  b : Line (R ⊓ Q)
  spans : (R ⊓ P) ⊔ (R ⊓ Q) = R

theorem cuts (p : Two P) (q : Two Q) (r : Two R) (sep : Disjoint P Q)
    (rp : ¬ Disjoint R P) (rq : ¬ Disjoint R Q) : Cuts P Q R := by
  have a := meet_line r p (fun e => rq (e.symm ▸ sep)) rp
  have b := meet_line r q (fun e => rp (e.symm ▸ sep.symm)) rq
  refine ⟨a,b,Submodule.eq_of_le_of_finrank_le (sup_le inf_le_left inf_le_left) ?_⟩
  have d : Disjoint (R ⊓ P) (R ⊓ Q) := sep.mono inf_le_right inf_le_right
  have t := Submodule.finrank_sup_add_finrank_inf_eq (R ⊓ P) (R ⊓ Q)
  rw [disjoint_iff.mp d,finrank_bot,add_zero,show finrank ℂ (R ⊓ P : Sub) = 1 from a,
    show finrank ℂ (R ⊓ Q : Sub) = 1 from b] at t
  rw [t,show finrank ℂ R = 2 from r]

theorem low_line {a : V} (ha : a ∈ P) (hb : a ∈ Q) (ne : a ≠ 0) (p : Line P) (q : Line Q) :
    P = Q := by
  have t : (P ⊓ Q : Sub) ≠ ⊥ := by
    intro h
    have m : a ∈ (P ⊓ Q : Sub) := ⟨ha,hb⟩
    rw [h,Submodule.mem_bot] at m
    exact ne m
  exact (p.unique inf_le_left t).symm.trans (q.unique inf_le_right t)

theorem Cuts.shared (r : Cuts P Q R) (s : Cuts P Q S)
    (sep : Disjoint P Q) (m : ¬ Disjoint R S) :
    R ⊓ P = S ⊓ P ∨ R ⊓ Q = S ⊓ Q := by
  obtain ⟨x,hx,nx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (meet_ne m)
  have r' : x ∈ (R ⊓ P) ⊔ (R ⊓ Q) := r.spans.symm ▸ hx.1
  have s' : x ∈ (S ⊓ P) ⊔ (S ⊓ Q) := s.spans.symm ▸ hx.2
  obtain ⟨a,ha,b,hb,ab⟩ := Submodule.mem_sup.mp r'
  obtain ⟨c,hc,d,hd,cd⟩ := Submodule.mem_sup.mp s'
  have eq : a-c = d-b := by rw [sub_eq_sub_iff_add_eq_add]; exact ab.trans (cd.symm.trans (add_comm _ _))
  have ac : a = c := sub_eq_zero.mp (Submodule.disjoint_def.mp sep _
    (P.sub_mem ha.2 hc.2) (by rw [eq]; exact Q.sub_mem hd.2 hb.2))
  subst c
  have bd := add_left_cancel (ab.trans cd.symm)
  subst d
  by_cases na : a = 0
  · have nb : b ≠ 0 := fun e => nx (by rw [← ab,na,e,add_zero])
    have l := low_line hb hd nb r.b s.b
    exact Or.inr l
  · exact Or.inl (low_line ha hc na r.a s.a)

end Rank41.Plane

#print axioms Rank41.Plane.Cuts.shared
#print axioms Rank41.Plane.cuts
