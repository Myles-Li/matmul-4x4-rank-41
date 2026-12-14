import SevenOutside

/-! # Excluding the seven-dimensional system -/

noncomputable section
namespace Rank41.Seven
open Module Matrix Rank41.Incidence Rank41.Radial
open Pencil Restriction Twv

variable {r : Radial 40} {t : Twv.Frame r} {f : TestForm}


open Filter Topology

theorem impossible {C : Submodule ℂ (End ℂ V)} {m : Model C r.y}
    (p : Presentation r m) (d : p.detects r.y) : False := by
  apply not_broad p.ceiling
  intro H z a n
  let D : Option (Bad r) → Submodule ℂ V
    | none => H
    | some I => I.space
  have k (i) : D i ≠ ⊤ := by
    cases i with
    | none => exact z
    | some I => exact I.proper
  have e (v : V) : ∀ᶠ t in 𝓝 (0 : ℂ), Net C (step r.y v t) ∧ p.detects (step r.y v t) :=
    (m.net.near v).and (p.near m d v)
  obtain ⟨b,⟨g,j⟩,u,w⟩ := off_walls n D k (fun b => Net C b ∧ p.detects b)
    e (fun _ h => h.1.ny)
  obtain ⟨B,l,rkB,q⟩ := g.choose_plane D w
  obtain ⟨x,rfl⟩ := m.sur.ge l.1
  have h := p.free_of_detects (x := x) j l.2 (fun I => q (some I))
  exact ⟨_,p.rich x rkB h,q none,fun v => u (g.inside l v)⟩

theorem no_seven (q : t.Seven f) (two : r.I.card = 2)
    (e : Eligible (entries r.A) (entries r.N)) : False := by
  obtain ⟨m,p,_,s,l⟩ := bridge q e
  exact impossible p (p.detects_here two q s l)

theorem no_three {v : Radial 40} (t : Twv.Frame r) (a : r.FinalChart v)
    (d : finrank ℂ r.pairSpace = 3) : False := by
  obtain ⟨_,_,f,q⟩ := t.only_seven a d
  exact no_seven q a.chosen.two a.chosen.eligible

end Rank41.Seven

#print axioms Rank41.Seven.no_seven
#print axioms Rank41.Seven.no_three
