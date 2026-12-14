import ExtraCenterMinor
import ExtraCenterReduce
import ExtraCenterPrice

/-! # A lift of a constant output direction -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter

open Poles
variable {r : Radial 40} {s : Split r} {b : V} {B : r.pairSpace} {J : Finset (Fin 40)}


namespace Face
variable (p : Face s) (f : Arc s)

theorem new_column (el : Eligible (entries r.A) (entries r.N)) {a : ℂ} {k : Fin 4 → T}
    {m : ℕ} (h : p.Chosen f a k m) {L : Mat4} (e : L ∈ s.effects) (l : L ∈ s.remaining) :
    ∃ w : ℂ → Words 40, ∃ u, Runs w (f.total k - f.d) u ∧
      s.restrictedSyn (f.u a) (coordinateMap s.restᶜ (w a)) = (f.table k a).det • L ∧
      ∀ t, s.Z (f.u t) (w t) = 0 := by
  obtain ⟨Q,q⟩ := f.table_runs k
  let δ := f.rowPrice ∘ k
  let P := f.table k
  have work (j : Fin 4) : ∃ w : ℂ → Words 40, ∃ u, Runs w (f.total k - f.d) u ∧
      s.restrictedSyn (f.u a) (coordinateMap s.restᶜ (w a)) =
        vecMulVec (cofactor (P a) L j) ((P a).col j) ∧
      ∀ t, s.Z (f.u t) (w t) =
        s.effects.mkQ (vecMulVec (cofactor (P t) L j) ((P t).col j)) := by
    have d := minor_runs (P := P) (δ := δ) q (Runs.const L) j
    have c := f.price_minor k j
    rw [← c.2]
    exact p.lift_row f el a (k j) c.1 d (p.cofactor_cut f el h l j)
  choose w u hw ha hs using work
  have b := run_sum Finset.univ (fun i _ => hw i)
  refine ⟨_,_,b,?_,?_⟩
  · rw [map_sum,map_sum]
    simp_rw [ha]
    exact cofactor_total _ _
  intro t
  rw [map_sum]
  simp_rw [hs]
  rw [← map_sum,cofactor_total,map_smul,
    show s.effects.mkQ L = 0 from (Submodule.Quotient.mk_eq_zero _).mpr e,smul_zero]

end Face

end Rank41.Extra

#print axioms Rank41.Extra.Face.new_column
