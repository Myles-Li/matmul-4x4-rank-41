import ExtraPoles

/-! # Local completion of the projected synthesis at every parameter -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter

open Poles
variable {r : Radial 40} {s : Split r} {b : V} {B : r.pairSpace} {J : Finset (Fin 40)}


theorem same_loss (two : r.I.card = 2) (p q : Row r J)
    (m : q.C ∈ s.lost B) : p.C ∈ s.lost B := by
  have a : finrank ℂ (tests r J) ≤ 1 := by
    rw [q.eq]
    exact tests_small (by decide) two q.nv
  have b : Submodule.span ℂ {q.C} = tests r J :=
    Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr q.test)
      (a.trans (finrank_span_singleton q.nonzero).ge)
  exact ((Submodule.span_singleton_le_iff_mem _ _).mpr m) (b.ge p.test)

theorem outside_image {p : Row r J} (m : p.C ∈ s.lost B) {i : Fin 40}
    (n : p.weight i ≠ 0) :
    s.effects.mkQ (r.F.output i) ∉ LinearMap.range (s.Z B) := by
  rintro ⟨w,h⟩
  rw [Split.Z,LinearMap.comp_apply,← sub_eq_zero,← map_sub,Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero] at h
  have e : r.F.output i ∈ LinearMap.range (syn r B) ⊔ s.effects :=
    (Submodule.sub_mem_iff_right _ (Submodule.mem_sup_left
      (show syn r B w ∈ LinearMap.range (syn r B) from ⟨_,rfl⟩))).mp (Submodule.mem_sup_right h)
  apply n
  rw [Row.weight,pairing_swap]
  exact (orthMat_iff _ _).mp (s.lost_iff.mp m) _ e

namespace Arc
variable (f : Arc s)

theorem cover {d : ℕ} (nd : finrank ℂ s.Result = d + 1)
    (out : Basis (Fin d ⊕ Unit) ℂ s.Result)
    (fp : Outside (flatWall r.F) r.y) (fq : Outside (fillWall r.F) r.y)
    {m : ℕ} (pay : ∀ J ∈ f.due, f.Pays J m) :
    ∃ (g : ℂ → ℂ) (e : ℂ), Runs g (f.due.card*m) e ∧ e ≠ 0 ∧
      ∀ a, CoversAt out (fun t => s.Z (f.u t)) g a := by
  obtain ⟨g,e,c,ne,k⟩ := f.collect f.due m pay
  refine ⟨g,e,c,ne,?_⟩
  intro t
  by_cases sur : Function.Surjective (s.Z (f.u t))
  · exact CoversAt.full out f.Z_runs c.curve sur
  obtain ⟨d,J,q,h⟩ := (f.sample fp fq t).loss sur
  obtain ⟨p,hp⟩ := k _ (f.due_iff.mpr ⟨q,t,h⟩)
  obtain ⟨i,ni,hg⟩ := hp t
  apply CoversAt.loss out f.Z_runs (Nat.add_right_cancel (d.trans nd))
    (outside_image (same_loss f.trial.two p q h) ni) (x := Pi.single i 1) _ hg
  intro w
  rw [Split.Z,LinearMap.comp_apply,syn_single,map_smul]
  rfl

end Arc

end Rank41.Extra

#print axioms Rank41.Extra.Arc.cover
