import ExtraUniqueRow

/-! # Exactly one relation at a general direction -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter

open Poles
variable {r : Radial 40} {s : Split r} {b : V} {B : r.pairSpace} {J : Finset (Fin 40)}


structure Regular (r : Radial 40) (s : Split r) (b : V) : Prop where
  peak : Peak r b
  moves : s.Moves b
  uniform : Uniform r b
  four : Four r b
  both : ∀ j, accepts r.F j r.y b

theorem Trial.regular (a : Trial r s) (f : r.BroadColumns) (p : simultaneous r.F r.y) :
    ∃ W, General W ∧ ∀ b, W b → Regular r s b := by
  obtain ⟨Q,q,u⟩ := uniform_general r
  obtain ⟨W,h,v⟩ := s.moves_general (joint_general q (joint_general (peak_open r)
    (joint_general (r.four_general a.g f) (open_both r.F r.y p))))
  refine ⟨W,h,fun b e => ?_⟩
  obtain ⟨⟨j,k,l,m⟩,t⟩ := v b e
  exact ⟨k,t,u _ j,l,m⟩

theorem Arc.only_one (f : Arc s) (fp : Outside (flatWall r.F) r.y)
    (fq : Outside (fillWall r.F) r.y) (p : Regular r s f.b)
    (e : Eligible (entries r.A) (entries r.N)) :
    finrank ℂ (outsideQuads s f.b) = 1 := by
  rcases f.relations fp fq p.peak e with h|⟨v,_⟩
  · exact h
  obtain ⟨q⟩ := make_double (B := f.v) ⟨f.inf,f.base,f.nv,f.trial.circuit⟩ v
  exact (q.impossible f.trial.two f.trial.more p.moves p.uniform p.four p.both).elim

end Rank41.Extra

#print axioms Rank41.Extra.Trial.regular
#print axioms Rank41.Extra.Arc.only_one
