import ExtraExposed

/-! # The physical map remains injective at every finite parameter -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter

open Poles
variable {r : Radial 40} {s : Split r} {b : V} {B : r.pairSpace} {J : Finset (Fin 40)}


theorem Trial.stable (a : Trial r s)
    (p : Outside (flatWall r.F) r.y) (q : Outside (fillWall r.F) r.y)
    {z : V} (y : Outside (ground r.F) z) (v : z ∈ domain r.y b) (f : FreeRow r.y b)
    (e : Entire r b) (m : B ∈ r.onPlane b) (nb : B ≠ 0) : Function.Injective (s.H b B) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro t h
  by_contra n
  have u := a.exposed m (entire_inj e f _ m nb) n h
  have w : r.panel b t ≠ 0 := fun j => n (r.panel_inj f (j.trans (map_zero _).symm))
  apply one_impossible p q y w _ u
  have k := r.panel_at b t ⟨z,v.1⟩
  exact k.trans (by rw [show b ⬝ᵥ (⟨z,v.1⟩ : perp r.y).val = 0 from v.2,zero_smul])

theorem Arc.stable (f : Arc s) (p : Outside (flatWall r.F) r.y)
    (q : Outside (fillWall r.F) r.y) (t : ℂ) :
    Function.Injective (s.H (f.a+t • f.b) (f.u t)) :=
  f.trial.stable p q f.outside ⟨f.line.yz,f.line.zero_at t⟩
    (f.line.free_at t) (f.line.move t) (f.finite t) (f.nz t)

end Rank41.Extra

#print axioms Rank41.Extra.Arc.stable
