import ExtraPeak

/-! # Full projected synthesis at infinity -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter

open Poles
variable {r : Radial 40} {s : Split r}

namespace Arc
variable (f : Arc s)


theorem full (fp : Outside (flatWall r.F) r.y) (fq : Outside (fillWall r.F) r.y)
    (peak : Peak r f.b) : Function.Surjective (s.Z f.v) := by
  obtain ⟨t,h⟩ := f.spanning fp fq
  rw [s.onto_iff]
  apply bot_unique
  intro C m
  rw [Submodule.mem_bot]
  by_contra ne
  obtain ⟨a,na⟩ := detect_row ne
  apply na
  apply h
  have y : C ∈ s.lost (f.u t) := by
    intro i hi
    exact m i (fun j => hi (Finset.mem_sdiff.mpr
      ⟨f.smaller peak t (Finset.mem_sdiff.mp j).1,(Finset.mem_sdiff.mp j).2⟩))
  exact fun i => s.lost_row f.trial.g.cov (f.finite t) y a (slot i)

theorem sample (fp : Outside (flatWall r.F) r.y) (fq : Outside (fillWall r.F) r.y) (t : ℂ) :
    Sample s (f.a+t • f.b) f.z (f.u t) :=
  ⟨f.trial,f.finite t,f.stable fp fq t,f.line.free_at t,⟨f.line.yz,f.line.zero_at t⟩,f.rows⟩

theorem Z_runs (w : Words 40) :
    Runs (fun t => s.Z (f.u t) w) f.d (s.Z f.v w) :=
  (f.syn_runs w).map s.effects.mkQ

end Arc

end Rank41.Extra

#print axioms Rank41.Extra.Arc.full
#print axioms Rank41.Extra.Arc.Z_runs
