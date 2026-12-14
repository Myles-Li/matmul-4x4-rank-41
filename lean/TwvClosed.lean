import TwvFullLayer
import TwvSmallLayer

/-! # Closure of every induced layer of size at most four -/

noncomputable section
namespace Rank41.Twv
open Module Matrix Rank41.Incidence Rank41.Radial
variable {n : ℕ} {r : Radial n}


theorem positive_sub {X : Type} [AddCommMonoid X] [Module ℂ X] [Module.Finite ℂ X]
    {D : Submodule ℂ X} (h : D ≠ ⊥) : 0 < finrank ℂ D := by
  let _ := Module.addCommMonoidToAddCommGroup ℂ (M := X)
  exact finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr h)

namespace Frame
variable (t : Frame r)

theorem closed_line (two : r.I.card = 2) (wide : Wide r.F r.y)
    (dim : finrank ℂ t.live = 1) (k : finrank ℂ (LinearMap.ker t.res) = 2)
    (h : t.nullRows = ⊥) : t.Closed := by
  intro s hs c
  obtain ⟨u,d,z,w,p⟩ := t.zero_section dim k h c
  obtain ⟨T,l,_,_,f⟩ := t.gen_lift two wide z
  obtain ⟨x,hx⟩ := t.exact_base two (l.1 c) ((f c).1.trans w)
  have e := (f c).2
  rw [← hx,pulse_base,t.normalized] at e
  have m : pulse n c (T d) ∈ t.live := by
    rw [l.switch,← hx,pulse_base]
    exact t.gen e d
  obtain ⟨ls,ys,bs⟩ := (t.slice_iff _).mp hs
  obtain ⟨a,ha⟩ := line_scale dim (t.gen z d) p ys
  obtain ⟨v,hv⟩ := t.base_difference two ls ((l.1 d).smul a)
    (by rw [map_smul,(f d).1,ha])
  rw [hv,map_add,pulse_base,t.normalized,map_smul,(f d).2,smul_zero,add_zero] at bs
  rw [hv,map_add,pulse_base,map_smul]
  exact t.live.add_mem (t.base_proper dim z w p bs) (t.live.smul_mem _ m)

theorem closed (size : n ≤ 40) (two : r.I.card = 2) (s : ¬ r.HasPair)
    (e : Eligible (entries r.A) (entries r.N)) (w : Wide r.F r.y)
    (h : NoColumn r) (pos : 0 < finrank ℂ r.pairSpace)
    (small : finrank ℂ r.pairSpace ≤ 4) : t.Closed := by
  by_cases all : t.piece = ⊤
  · exact t.closed_full two w all
  by_cases z : t.live = ⊥
  · exact t.closed_zero two z
  have a : 0 < finrank ℂ t.live :=
    positive_sub z
  have k := t.min_flat s pos
  have d := t.dim_piece
  have less := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr all)
  rw [finrank_top] at less
  have f : finrank ℂ (LinearMap.ker t.res) = 2 := by omega
  exact t.closed_line two w (by omega) f (t.no_null size two s e w h f)

end Frame

end Rank41.Twv

#print axioms Rank41.Twv.Frame.closed_line
#print axioms Rank41.Twv.Frame.closed
