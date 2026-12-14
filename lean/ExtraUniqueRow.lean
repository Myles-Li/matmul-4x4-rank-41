import ExtraDetectRow

/-! # The two-group alternative also gives at most one relation -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter

open Poles
variable {r : Radial 40} {s : Split r} {b : V} {B : r.pairSpace} {J : Finset (Fin 40)}


open Minor

theorem row_bound {H : T →ₗ[ℂ] Mat4} {C : Mat4} (inj : Function.Injective H)
    (p : r.Normal b) (f : Four r b) (S : Submodule ℂ Extn.Quad) (sym : S ≤ symmetric)
    (all : ∀ Q ∈ S, ∀ i, InStripe r b C (stripe H Q i)) : finrank ℂ S ≤ 1 := by
  by_cases z : S = ⊥
  · rw [z,finrank_bot]; decide
  obtain ⟨Q,m,n⟩ := Submodule.exists_mem_ne_zero_of_ne_bot z
  obtain ⟨i,j,t⟩ := pick_stripe inj (sym m) n
  have nz : stripe H Q i ≠ 0 := fun k => t (congrFun k j)
  have par W (e : W ∈ S) (k) := InStripe.parallel p f (all Q m i) (all W e k) nz
  obtain ⟨l,hl⟩ := stripe_witness inj (sym m) t (par Q m)
  have sub : S ≤ Extn.line Q := by
    intro W e
    obtain ⟨a,k⟩ := par W e i
    have g := S.sub_mem e (S.smul_mem a m)
    have v : stripe H (W - a • Q) i = 0 := by
      change stripe H W i - a • stripe H Q i = 0
      exact sub_eq_zero.mpr k
    exact Submodule.mem_span_singleton.mpr ⟨a,(sub_eq_zero.mp
      (vanish_stripe inj (sym g) hl (par _ g) v)).symm⟩
  exact (Submodule.finrank_mono sub).trans (line_le _)

theorem Double.impossible (q : Double s b B) (two : r.I.card = 2)
    (h : finrank ℂ r.E < finrank ℂ r.pairSpace) (k : s.Moves b)
    (reg : Uniform r b) (f : Four r b) (good : ∀ j, accepts r.F j r.y b) : False := by
  obtain ⟨i,hi,j,hj,_,t⟩ := q.two_way k h
  obtain ⟨J,inH⟩ := q.split_at reg hi hj t
  have move := q.toStage.shift two inH (good _)
  have a := row_bound (q.pt.faithful q.m q.nb) q.pt.nrm f (outsideQuads s b)
    (fun Q e => blends_sym ⊤ (in_panel Q e.1))
    (fun _ m => q.toStage.align two inH move m)
  rw [q.dim] at a
  contradiction

end Rank41.Extra

#print axioms Rank41.Extra.Double.impossible
