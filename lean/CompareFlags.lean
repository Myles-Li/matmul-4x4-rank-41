import CommonFlags

/-! # Comparing three distinct choices of radial parameter -/

noncomputable section
namespace Rank41.Radial
open Module Matrix Rank41.Incidence
variable {n : ℕ} (r : Radial n)

open Restriction Pencil

open Filter Topology
open scoped Matrix.Norms.Elementwise


structure HighFlag (r s : Radial 40) : Prop extends r.Mirror s where
  chosen : r.Selected
  other : s.Selected
  large : 16 ≤ finrank ℂ r.simult
  broad : r.BroadColumns
  screen : Screened r.F r.y
  second : Screened s.F s.y
  vis : r.VisibleAxes s

variable {r s u v x y : Radial 40} {t b : ℂ}

theorem HighFlag.twin (h : r.HighFlag s) : r.Twin s := ⟨h.toMirror,h.vis.exists⟩

theorem HighFlag.alt (h : r.HighFlag s) :
    r.Ample s ∨ (r.Seventeen ∧ r.Concentrated s) :=
  h.twin.dichotomy h.chosen h.other h.screen h.second h.broad h.large

theorem HighFlag.two (h : r.HighFlag s) : r.TwoAt s := by
  rcases h.alt with a|⟨_,a⟩
  · exact a.two_at
  exact a.1

theorem HighFlag.compare (a₀ : r.HighFlag s) (b₀ : u.HighFlag v)
    (k : s.Turn v t) (nt : t ≠ 0) : r.Ample s ↔ ¬u.Ample v := by
  have m := a₀.toMirror
  have j := b₀.toMirror
  have vis := a₀.vis
  have o := a₀.other
  have small := (m.opposite a₀.chosen o a₀.large).2
  have q := a₀.two
  have q' : u.TwoAt s := fun a => (b₀.two a).trans (k.reverse.enough _)
  have z := r.axes_match o.read m.sy.symm (j.sy.symm.trans k.y) q q' small
  have g : ¬ r.axisPlane ≤ perp u.d := by
    rw [z]
    intro l
    exact one_ne_zero ((u.axis_d 0).symm.trans (l (u.in_axes 0)))
  obtain ⟨a,see,n⟩ := (vis.and ((r.escape_axis g).filter_mono (nhdsNE_le_cofinite 0))).exists
  obtain ⟨b,lb⟩ := u.axes_open (z.le (r.in_axes a)) n
  obtain ⟨c,lc⟩ := Submodule.mem_span_singleton.mp lb
  have nc : c ≠ 0 := by intro p; rw [p,zero_smul] at lc; exact u.axis_ne b lc.symm
  have back : r.axis a ∈ ray (u.axis b) := Submodule.mem_span_singleton.mpr
    ⟨c⁻¹,by rw [← lc,inv_smul_smul₀ nc]⟩
  constructor
  · intro A B
    obtain ⟨w,p,d,e⟩ := A a
    obtain ⟨w',p',d',e'⟩ := B b
    exact no_joint m j k nt p d p' d' lb see e
      (e'.trans (Submodule.finrank_mono (u.transmitting_multiple v back)))
  intro nb
  rcases a₀.alt with ha|⟨x₀,x₁⟩
  · exact ha
  obtain ⟨u₀,u₁⟩ := b₀.alt.resolve_left nb
  obtain ⟨_,_,A⟩ := m.front.row
  obtain ⟨_,_,B⟩ := j.front.row
  obtain ⟨w,p⟩ := A.onto (-a,1)
  obtain ⟨w',p'⟩ := B.onto (-b,1)
  exact (no_double m j k nt (w := w) (z := w') (a := a) (b := b)
    (congrArg Prod.fst p) (congrArg Prod.snd p)
    (congrArg Prod.fst p') (congrArg Prod.snd p') lb back see z x₁ u₁ x₀ u₀).elim

theorem Turn.connect (k : s.Turn v t) (l : s.Turn y b) : v.Turn y (b-t) := by
  refine ⟨l.F.trans k.F.symm,l.i.trans k.i.symm,l.j.trans k.j.symm,?_,
    l.y.trans k.y.symm,l.p.trans k.p.symm,l.I.trans k.I.symm⟩
  rw [l.x,k.x,k.p,step,step,step,add_assoc,← add_smul,add_sub_cancel]

theorem HighFlag.no_three (a : r.HighFlag s) (c : u.HighFlag v) (d : x.HighFlag y)
    (k : s.Turn v t) (l : s.Turn y b) (nt : t ≠ 0) (nb : b ≠ 0) (ne : b ≠ t) : False := by
  have A := a.compare c k nt
  have B := a.compare d l nb
  have C := c.compare d (k.connect l) (sub_ne_zero.mpr ne)
  tauto

end Rank41.Radial

#print axioms Rank41.Radial.HighFlag.no_three
