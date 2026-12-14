import PlainRead

/-! # One pencil member detects the entire common kernel -/

noncomputable section
namespace Rank41.Twv
open Module Matrix Rank41.Incidence Rank41.Radial
open Pencil Restriction CoefficientRankSum RectangularCompletion

variable {r : Radial 40} {D : Submodule ℂ V}


namespace Frame
variable (t : Frame r)

local instance (t : Frame r) : AddCommGroup t.blank :=
  Module.addCommMonoidToAddCommGroup ℂ
local instance (t : Frame r) : AddCommGroup t.nullRows :=
  Module.addCommMonoidToAddCommGroup ℂ


variable [FiniteDimensional ℂ t.blank]

theorem witness (a : Pencil2.Pair t.readColumn) :
    ∃ T : t.blank, T ≠ 0 ∧ ∀ M ∈ t.fixedKernel, (∀ e, M *ᵥ t.readColumn e T = 0) → M = 0 := by
  obtain ⟨w,h⟩ := t.representation
  let K (i : Fin 40) := LinearMap.ker ((LinearMap.proj i).comp w)
  obtain ⟨T,n,l⟩ := general_vector (show 0 < finrank ℂ t.blank by rw [a.three];decide) K
  refine ⟨T,n,?_⟩
  intro M m p
  have q := t.plain_read m (h T) p
  have f (U : t.blank) : diag r.F M (w U) = 0 := by
    funext i
    change r.F.left i M * w U i = 0
    by_cases e : w T i = 0
    · have z : w U i = 0 := (l i e).ge Submodule.mem_top
      rw [z,mul_zero]
    have b : r.F.left i M * w T i = 0 := congrFun q i
    rw [(mul_eq_zero.mp b).resolve_right e,zero_mul]
  have z : LinearMap.ker M.mulVecLin = ⊤ :=
    a.spans (fun e U => t.plain_back m (h U) (f U) e)
  apply Matrix.mulVec_injective
  funext x
  rw [zero_mulVec]
  exact z.ge Submodule.mem_top

theorem visible_pair (a : Pencil2.Pair t.readColumn) :
    finrank ℂ t.fixedKernel ≤ 8 ∧ ∃ e : t.Coords, e ≠ 0 ∧
      ∀ M ∈ t.fixedKernel, (∀ T, M *ᵥ t.readColumn e T = 0) → M = 0 := by
  obtain ⟨T,n,h⟩ := t.witness a
  let R := t.readColumn.flip T
  let L := (R.lcomp ℂ V).comp (applyMat.domRestrict t.fixedKernel)
  have j : Function.Injective L := by
    apply (injective_iff_map_eq_zero _).mpr
    intro M z
    exact Subtype.ext (h M.val M.property (fun e => LinearMap.congr_fun z e))
  obtain ⟨e,k,l⟩ := a.contains n
  refine ⟨(LinearMap.finrank_le_finrank_of_injective j).trans
    (by rw [finrank_linearMap,a.two,dimV]),e,k,?_⟩
  intro M m v
  apply h M m
  intro i
  obtain ⟨a,q⟩ := l (show t.readColumn i T ∈ LinearMap.range R from ⟨i,rfl⟩)
  rw [← q,v]

end Frame

end Rank41.Twv

#print axioms Rank41.Twv.Frame.visible_pair
