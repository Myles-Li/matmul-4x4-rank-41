import MinorWedge
import PolesPosition

/-! # Faithfulness of the twenty-one panel products -/

noncomputable section
namespace Rank41.Minor
open Module Matrix Rank41.Incidence

open Radial Motion Filter


open Extn Poles

def term (p : Poles.Pair) : Quad := blend (slot p.val.1) (slot p.val.2)
def panelSpace := Submodule.span ℂ (Set.range term)

theorem panel_mem (x y : T) : blend x y ∈ panelSpace := by
  have gen : Submodule.span ℂ (Set.range slot) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [finrank_span_eq_card slots_independent,
      dimT,Fintype.card_fin])
  have extend (a : T) (h : ∀ i, blend a (slot i) ∈ panelSpace) (z : T) :
      blend a z ∈ panelSpace := by
    have k : Submodule.span ℂ (Set.range slot) ≤ panelSpace.comap (blend a) :=
      Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact h i)
    exact k (gen.ge Submodule.mem_top)
  apply extend
  intro i
  rw [blend_comm]
  apply extend
  intro j
  rcases le_total i j with a|a
  · exact Submodule.subset_span ⟨⟨(i,j),a⟩,rfl⟩
  rw [blend_comm]
  exact Submodule.subset_span ⟨⟨(j,i),a⟩,rfl⟩

variable {n : ℕ} {r : Radial n} {b : V}
def sample (r : Radial n) (b : V) (i : Fin n) : Form :=
  (LinearMap.proj i).comp ((read r).comp (r.panel b))

theorem sample_shot (g : r.Covered) (b : V) (u : r.pairSpace) :
    diagonal (sample r b) (word r u) = r.shot b u := by
  apply LinearMap.ext
  intro x
  have h : read r (r.panel b x) * word r u = r.shot b u x := by
    rw [read_scale,word_at,r.scale_x _ (r.panel_off g _ _),shot_apply]
  funext i
  exact (mul_comm _ _).trans (congrFun h i)

theorem complete (l : LinearIndependent ℂ (squares r b)) :
    panelSpace ⊓ LinearMap.ker (sumQuad (sample r b)) = ⊥ := by
  classical
  let L := sumQuad (sample r b)
  have h : Submodule.span ℂ (Set.range (squares r b)) ≤ panelSpace.map L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨p,rfl⟩
    apply (Submodule.smul_mem_iff _ (two_ne_zero (α := ℂ))).mp
    refine ⟨_,panel_mem (slot p.val.1) (slot p.val.2),?_⟩
    funext i
    exact sumQuad_blend (sample r b) _ _ _
  have d := Submodule.finrank_mono h
  rw [finrank_span_eq_card l,pair_card] at d
  have e : finrank ℂ panelSpace ≤ 21 := by
    have s := finrank_span_le_card (R := ℂ) (Set.range term)
    rw [Set.toFinset_card] at s
    exact s.trans ((Fintype.card_range_le _).trans pair_card.le)
  have m := Twv.balance panelSpace L
  apply Submodule.finrank_eq_zero.mp
  change finrank ℂ (panelSpace ⊓ LinearMap.ker L : Submodule ℂ Quad) = 0
  omega

end Rank41.Minor

#print axioms Rank41.Minor.complete
#print axioms Rank41.Minor.sample_shot
