import PlainPencil

/-! # A pencil member covering any given column plane -/

noncomputable section
namespace Rank41.Twv
open Module Matrix Rank41.Incidence Rank41.Radial
open Pencil Restriction CoefficientRankSum RectangularCompletion

variable {r : Radial 40} {D : Submodule ℂ V}


variable {E U : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]

namespace Pencil2
variable (C : E →ₗ[ℂ] U →ₗ[ℂ] V)

variable {C}

theorem Pair.contains (a : Pair C) {x : U} (n : x ≠ 0) :
    ∃ e : E, e ≠ 0 ∧ LinearMap.range (C.flip x) ≤ LinearMap.range (C e) := by
  let W := LinearMap.range (C.flip x)
  have w : finrank ℂ W = 2 := (LinearMap.finrank_range_of_inj (a.swap n)).trans a.two
  obtain ⟨D,d⟩ := Submodule.exists_isCompl (Submodule.span ℂ {x})
  have t := Submodule.finrank_add_eq_of_isCompl d
  rw [finrank_span_singleton n,a.three] at t
  let : AddCommGroup D := Module.addCommMonoidToAddCommGroup ℂ
  obtain ⟨e,f,k,l⟩ := a.find
  let A (v : E) := W.mkQ.comp ((C v).domRestrict D)
  have m := Submodule.finrank_quotient_add_finrank W
  rw [w,dimV] at m
  obtain ⟨b,bn,y,ny,z⟩ : ∃ b : E, b ≠ 0 ∧ ∃ y : D, y ≠ 0 ∧ C b y.val ∈ W := by
    rcases singular_member (A e) (A f) (by omega) (by omega)
      with ⟨y,r,h⟩|⟨c,y,r,h⟩
    · exact ⟨e,k,y,r,(Submodule.Quotient.mk_eq_zero _).mp h⟩
    refine ⟨f - c • e,sub_ne_zero.mpr (l c),y,r,(Submodule.Quotient.mk_eq_zero _).mp ?_⟩
    change W.mkQ (C _ _) = 0
    rw [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,map_sub,map_smul]
    exact sub_eq_zero.mpr h
  refine ⟨b,bn,?_⟩
  by_contra v
  have j : W ⊓ LinearMap.range (C b) < W :=
    lt_of_le_not_ge inf_le_left (fun h => v (h.trans inf_le_right))
  have g := Submodule.finrank_lt_finrank_of_lt j
  rw [w] at g
  have cx : C b x ∈ W ⊓ LinearMap.range (C b) := ⟨⟨b,rfl⟩,⟨x,rfl⟩⟩
  have cy : C b y.val ∈ W ⊓ LinearMap.range (C b) := ⟨z,⟨_,rfl⟩⟩
  have u : C b x ≠ 0 := fun q => n (a.inj b bn (q.trans (map_zero _).symm))
  have o := Seven.line_comparison (Nat.le_of_lt_succ g) cx u
    (show C b x ∈ Submodule.span ℂ {C b x} from Submodule.subset_span (Set.mem_singleton _))
  obtain ⟨s,r0⟩ := Submodule.mem_span_singleton.mp (o cy)
  have p : y.val ∈ Submodule.span ℂ {x} :=
    Submodule.mem_span_singleton.mpr ⟨s,a.inj b bn (by rw [map_smul,r0])⟩
  exact ny (Subtype.ext (Submodule.disjoint_def.mp d.disjoint _ p y.property))

end Pencil2

end Rank41.Twv

#print axioms Rank41.Twv.Pencil2.Pair.contains
