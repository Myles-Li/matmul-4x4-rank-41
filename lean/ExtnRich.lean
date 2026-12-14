import ExtnAlign

/-! # A fixed matching plane for infinitely many different leakage forms -/

noncomputable section
namespace Rank41.Extn
open Module Matrix Rank41.Incidence Radial Motion Pencil Filter
variable {n : ℕ} (r : Radial n)

def Rich {X Y : Type} (f : X → Y) (P : X → Prop) : Prop :=
  ∀ S : Set Y, S.Finite → ∃ x, P x ∧ f x ∉ S

section
variable {X Y : Type} {f : X → Y} {P Q R : X → Prop}

theorem Rich.split (h : Rich f P) (u : ∀ x, P x → Q x ∨ R x) : Rich f Q ∨ Rich f R := by
  by_contra! bad
  unfold Rich at bad
  push Not at bad
  obtain ⟨⟨A,a,m⟩,⟨B,b,n⟩⟩ := bad
  obtain ⟨x,hx,k⟩ := h _ (a.union b)
  exact k ((u x hx).imp (m x) (n x))

theorem Rich.some (h : Rich f P) : ∃ x, P x := by
  obtain ⟨x,a,_⟩ := h ∅ Set.finite_empty
  exact ⟨x,a⟩

theorem Rich.cut (h : Rich f P) (y : Y) : Rich f (fun x => P x ∧ f x ≠ y) := by
  intro S s
  obtain ⟨x,hx,k⟩ := h _ (s.insert y)
  exact ⟨x,⟨hx,fun e => k (.inl e)⟩,fun e => k (.inr e)⟩

end

variable {r} {b : V}

namespace Witness

def rayOf (v : Witness r b) := line v.s.l
def full (v : Witness r b) := ∀ i ∈ visible (r.thin b), v.u i ≠ 0

variable {v w : Witness r b}

theorem diff (h : v.rayOf ≠ w.rayOf) : v.s.l ∉ line w.s.l := by
  intro e
  have nv : v.s.l ≠ 0 := fun z => one_ne_zero (v.s.unit.symm.trans
    (congrArg (fun f : Form => f v.s.x) z))
  exact h (spans_small (X := Form) (line_le _) e nv).symm

theorem free' (a : Good r b) (h : v.rayOf ≠ w.rayOf) :
    LinearPencil.Free (diagonal (reads r b) w.u) (diagonal (reads r b) v.u) :=
  w.free v a (diff h)

theorem small (v : Witness r b) : rk (pulse r b v.u) ≤ 1 := by
  have sub : LinearMap.range (pulse r b v.u) ≤ line (pulse r b v.u v.s.x) := by
    rintro _ ⟨x,rfl⟩
    refine Submodule.mem_span_singleton.mpr ⟨v.s.l x,LinearMap.ext fun y => ?_⟩
    rw [LinearMap.smul_apply,v.s.eq,v.s.eq,v.s.unit,one_smul]
  exact (Submodule.finrank_mono sub).trans (line_le _)

theorem plane (m : Match (reads r b) w.u v.u) (h : v.rayOf ≠ w.rayOf) :
    ∀ x, w.s.l (m.P x) = 0 := by
  intro x
  have e : pulse r b w.u (m.P x) = pulse r b v.u (m.L x) :=
    congrArg (energy r b) (m.eq x)
  by_contra n
  apply diff h
  refine Submodule.mem_span_singleton.mpr ⟨v.s.l w.s.x,LinearMap.ext fun y => ?_⟩
  have ne : v.s.l (m.L x) ≠ 0 := fun z =>
    n ((w.s.zero_iff _).mp (e.trans ((v.s.zero_iff _).mpr z)))
  have a := LinearMap.congr_fun e w.s.x
  have k := LinearMap.congr_fun e y
  rw [w.s.eq,v.s.eq,w.s.unit,one_smul] at a
  rw [w.s.eq,v.s.eq,smul_comm _ (w.s.l y),a,smul_comm (w.s.l y) (v.s.l (m.L x)),
    ← sub_eq_zero,← smul_sub,smul_eq_zero] at k
  have t := k.resolve_left ne
  rw [smul_smul,← sub_smul,smul_eq_zero] at t
  rw [LinearMap.smul_apply,smul_eq_mul,mul_comm]
  exact sub_eq_zero.mp (t.resolve_right v.s.nonzero)

theorem mem (m : Match (reads r b) w.u v.u) (f : v.full) :
    determinant m.P m.L ∈ allRelations r b :=
  ⟨sym_minor _ _ _ _,fun i hi => matched_minor (m.eq e₁) (m.eq e₂) (.inr (f _ hi))⟩

theorem meets (a : Good r b) (h : v.rayOf ≠ w.rayOf)
    (d : finrank ℂ (localRelations (reads r b) w.u) ≤ 2) :
    Nonempty (Match (reads r b) w.u v.u) := by
  have k := ((LinearMap.range (pulse r b w.u)).finrank_add_le_finrank_add_finrank
    (LinearMap.range (pulse r b v.u))).trans (Nat.add_le_add w.small v.small)
  obtain ⟨m,_⟩ := a.meet (free' a h) d k
  exact ⟨m⟩

def Home (w : Witness r b) := finrank ℂ (localRelations (reads r b) w.u) ≤ 2 ∧
  ∀ Q ∈ allRelations r b, Q ≠ 0 → Q w.s.l ≠ 0

theorem home (a : Good r b) (t : Flexible r b) :
    ∃ w : Witness r b, w.Home := by
  obtain ⟨B,m,nB,⟨s⟩⟩ := a.root
  have u : ∃ q : SquareOf (pulse r b (rightWord r B)), q.l = s.l := by
    rw [pulse_right]; exact ⟨_,rfl⟩
  obtain ⟨q,hq⟩ := u
  have i : Function.Injective (diagonal (reads r b) (rightWord r B)) := by
    rw [diagonal_shot]; exact a.moving.inj _ m nB
  refine ⟨⟨_,q,i,a.clear t m nB⟩,a.local_size t.1 m nB s,?_⟩
  intro Q mQ nQ
  change Q q.l ≠ 0
  rw [hq]
  exact a.regular t.1 m nB s mQ nQ

end Witness

def Many (r : Radial n) (b : V) := Rich (Witness.rayOf (r := r) (b := b)) Witness.full

end Rank41.Extn

#print axioms Rank41.Extn.Witness.home
#print axioms Rank41.Extn.Witness.plane
