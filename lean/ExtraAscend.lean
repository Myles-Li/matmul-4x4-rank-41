import ExtraRetract

/-! # Returning to the two vector coordinates preserves uniqueness -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter

open Poles
variable {r : Radial 40} {s : Split r} {b : V} {B : r.pairSpace} {J : Finset (Fin 40)}


open Minor
namespace Turn

variable {F : Square ℂ (Fin 40)} {k : Key} {y : V} {Q : Tensor}

theorem Sol.parallel {Z : Tensor} (m : Sol r.F (key s) r.y b Q)
    (n : Sol r.F (key s) r.y b Z) (p : r.Normal b)
    (d : finrank ℂ (outsideQuads s b) = 1) (nz : Z ≠ 0) : ∃ c : ℂ, Q = c • Z := by
  obtain ⟨R,a,rfl⟩ := m.descend p
  obtain ⟨W,h,rfl⟩ := n.descend p
  have nw : W ≠ 0 := fun z => nz (by rw [z]; apply LinearMap.ext; intro l; rw [image_at,LinearMap.zero_apply,map_zero];rfl)
  have e : Extn.line W = outsideQuads s b := Submodule.eq_of_le_of_finrank_le
    ((Submodule.span_singleton_le_iff_mem _ _).mpr h)
    (d.le.trans (finrank_span_singleton nw).ge)
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp (e.ge a)
  refine ⟨c,LinearMap.ext fun l => ?_⟩
  rw [image_at,LinearMap.smul_apply,map_smul,LinearMap.smul_apply,image_at]

theorem ascend {Z : Extn.Quad} (two : r.I.card = 2) (h : Z ∈ outsideQuads s b) :
    Sol r.F (key s) r.y b (imageOf (inclusion r b) Z) := by
  have sym : Extn.Sym Z := blends_sym ⊤ (in_panel Z h.1)
  constructor
  · intro l t
    exact sym (l.comp (inclusion r b)) (t.comp (inclusion r b))
  · have a : r.A.comp (r.panel b) = 0 := LinearMap.ext fun x => (panel_cut x).1
    change imageOf _ Z (dual r.y b r.A) = 0
    rw [image_at,in_dual,a,map_zero,map_zero]
  · have a : r.N.comp (r.panel b) = 0 := LinearMap.ext fun x => (panel_cut x).2
    change imageOf _ Z (dual r.y b r.N) = 0
    rw [image_at,in_dual,a,map_zero,map_zero]
  intro i g
  have u := Finset.mem_compl.mp (show i ∈ s.restᶜ from g)
  rw [image_at,← LinearMap.comp_apply,in_dual]
  apply bare_zero two h
  · rintro rfl
    exact u (Finset.mem_union_left _ (r.ij_subset (by simp)))
  · rintro rfl
    exact u (Finset.mem_union_left _ (r.ij_subset (by simp)))
  exact fun e => u (Finset.mem_union_right _ e)

end Turn

end Rank41.Extra

#print axioms Rank41.Extra.Turn.Sol.parallel
#print axioms Rank41.Extra.Turn.ascend
