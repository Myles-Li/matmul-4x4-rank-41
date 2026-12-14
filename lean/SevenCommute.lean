import SevenMove

/-! # The cyclic relation forces commutativity -/

noncomputable section
namespace Rank41.Seven
open Module Matrix Rank41.Incidence Rank41.Radial
open Pencil Restriction Twv

variable {C : Submodule ℂ (End ℂ V)} {y : V}

namespace Net
variable (g : Net C y)

def defect (a b : V) (x : cubic C) :=
  (g.move a (g.move b x)).val - (g.move b (g.move a x)).val

theorem defect_at (a b c : V) (x : cubic C) :
    g.defect a b x c = (g.move a (g.move b x)).val c - (g.move b (g.move a x)).val c :=
  LinearMap.sub_apply _ _ _

theorem defect_mem (a b : V) (x : cubic C) : g.defect a b x ∈ center C y := by
  let p := g.move a (g.move b x)
  let q := g.move b (g.move a x)
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro c
    rw [defect_at]
    exact C.sub_mem (p.property.1 c) (q.property.1 c)
  · intro c d
    rw [defect_at,defect_at,LinearMap.sub_apply,LinearMap.sub_apply,(g.move a (g.move b x)).property.2 c d,
      (g.move b (g.move a x)).property.2 c d]
  change g.defect a b x y = 0
  rw [defect_at,g.read,g.read,g.swap,sub_self]

theorem cycle (a b c : V) (x : cubic C) :
    g.defect a b x c + g.defect b c x a + g.defect c a x b = 0 := by
  simp only [defect_at]
  rw [g.swap a c (g.move b x),g.swap b c (g.move a x),g.swap b a (g.move c x)]
  abel

theorem commute (a b : V) (x : cubic C) : g.move a (g.move b x) = g.move b (g.move a x) := by
  apply Subtype.ext
  apply sub_eq_zero.mp
  change g.defect a b x = 0
  by_contra h
  let z := g.defect a b x
  have m := g.defect_mem a b x
  have u : finrank ℂ (center C y) = 1 := le_antisymm (center_dim g)
    (positive_sub (fun e => h (show _ ∈ (⊥ : Submodule ℂ (V →ₗ[ℂ] End ℂ V)) by rwa [← e])))
  have l : LinearMap.range z ≤ Submodule.span ℂ {z a} ⊔ Submodule.span ℂ {z b} := by
    rintro _ ⟨c,rfl⟩
    obtain ⟨p,hp⟩ := line_scale u m h (g.defect_mem b c x)
    obtain ⟨q,hq⟩ := line_scale u m h (g.defect_mem c a x)
    have t := g.cycle a b c x
    rw [← hp,← hq,LinearMap.smul_apply,LinearMap.smul_apply,add_assoc] at t
    rw [show z c = -(p • z a + q • z b) from eq_neg_of_add_eq_zero_left t]
    exact Submodule.neg_mem _ (Submodule.mem_sup.mpr
      ⟨_,Submodule.mem_span_singleton.mpr ⟨p,rfl⟩,_,Submodule.mem_span_singleton.mpr ⟨q,rfl⟩,rfl⟩)
  have one (T : End ℂ V) : finrank ℂ (Submodule.span ℂ {T}) ≤ 1 := by
    classical
    simpa using finrank_span_le_card (R := ℂ) ({T} : Set (End ℂ V))
  have v := (Submodule.finrank_mono l).trans
    ((Submodule.finrank_add_le_finrank_add_finrank _ _).trans
      (Nat.add_le_add (one _) (one _)))
  exact (by decide : ¬3 ≤ 2) ((pencil_rank g m h).trans v)

end Net

end Rank41.Seven

#print axioms Rank41.Seven.Net.commute
