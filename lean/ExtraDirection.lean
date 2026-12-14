import ChartForty
import ProjectedSlices
import ExtnFaithful

/-! # A moving direction would force a second singular multiplier -/

noncomputable section
namespace Rank41.Radial
open Module Matrix Rank41.Incidence
variable {n : ℕ} (r : Radial n)

open Restriction Pencil


open Motion

def NoCross : Prop :=
  ∀ {z : perp r.y}, z ≠ 0 → ∀ {u w : V}, u ≠ 0 → w ∉ ray u →
    u ∈ r.slots z → w ∈ r.slots z → ∀ {D : Submodule ℂ V}, finrank ℂ D = 2 →
      ground r.F (r.missing z u ∩ r.missing z w) ≤ D → False

theorem family_y (B : r.pairSpace) : r.family r.y B = 0 := by
  apply LinearMap.ext
  intro a
  rw [family_apply]
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  obtain ⟨i,j,k,l,e⟩ := r.span4 a
  have m : r.surface r.y a = i • r.X + j • r.P := by
    rw [← e,surface_apply,add_vecMulVec,add_vecMulVec,add_vecMulVec,
      smul_vecMulVec,smul_vecMulVec,smul_vecMulVec,smul_vecMulVec]
    simp [adjust_eq,X,P,r.g.ax,r.g.nx,r.g.ad,r.g.nd,r.g.ae,r.g.ne,r.pure.ap,r.pure.np,A,N]
    abel
  rw [m,send_add,send_smul,send_smul,← r.mate_eq B]
  exact r.realWords.add_mem (r.realWords.smul_mem _ ⟨_,r.pair_le B.property,rfl⟩)
    (r.realWords.smul_mem _ ⟨_,(r.pair_rows (r.mate_eq B)).2,rfl⟩)

variable {b c : V} {B : r.pairSpace} {z : perp r.y}

theorem singular_exists (g : r.Covered) (p : r.AtColumn b B z)
    (nc : normalPair r.y b c) (m : r.Varies b c B) (a : 2 ≤ finrank ℂ (LinearMap.ker (r.family b))) :
    ∃ W : r.pairSpace, W ≠ 0 ∧ r.family b W = 0 ∧ ¬ Function.Injective (r.shot b W) := by
  by_contra! all
  have t : ¬ LinearMap.ker (r.family b) ≤ Submodule.span ℂ {B} := by
    intro l
    have e := (a.trans (Submodule.finrank_mono l)).trans
      (finrank_span_le_card (R := ℂ) {B})
    simp at e
  obtain ⟨W,h,k⟩ := Set.not_subset.mp
    (show ¬ (LinearMap.ker (r.family b) : Set r.pairSpace) ⊆ Submodule.span ℂ {B} from t)
  have nw : W ≠ 0 := fun e => k (e ▸ Submodule.zero_mem _)
  have hW : r.family b W = 0 := h
  apply wide_variation (r.vary_cross g p.phys m W) (r.transRow_rank g p.nb nc p.phys p.inj)
    ((Submodule.finrank_mono (sup_le (r.physical_thin g p.phys)
      (r.physical_thin g hW))).trans (r.dim_thin p.nb).le) p.inj (all _ nw hW)
  intro t
  change Function.Injective (r.shots b B - t • r.shots b W)
  rw [← map_smul,← map_sub]
  by_cases n : t = 0
  · rw [n,zero_smul,sub_zero]; exact p.inj
  have nw' : B - t • W ≠ 0 := by
    intro e
    exact k (Submodule.mem_span_singleton.mpr ⟨t⁻¹,by rw [sub_eq_zero.mp e,inv_smul_smul₀ n]⟩)
  exact all _ nw' (by rw [map_sub,map_smul,hW,p.phys,smul_zero,sub_zero])

end Rank41.Radial

#print axioms Rank41.Radial.family_y
#print axioms Rank41.Radial.singular_exists
