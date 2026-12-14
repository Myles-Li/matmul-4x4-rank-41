import MinorJump

/-! # One-dimensional kernels along a general line -/

noncomputable section
namespace Rank41.Minor
open Module Matrix Rank41.Incidence

open Radial Motion Filter


open Poles Extn Pencil Restriction
variable {r : Radial 40} {a b z : V} {u : r.pairSpace}

theorem always (p : Contact r b u)
    (h : ∀ c, ∃ v, r.family b v + r.family c u = 0) :
    LinearIndependent ℂ (squares r b) := by
  simpa only [mul_one] using p.independent 1 (fun _ e => False.elim (one_ne_zero e)) (by
    intro c
    obtain ⟨v,hv⟩ := h c
    refine ⟨v,fun _ e => False.elim (one_ne_zero e),?_⟩
    intro x
    apply (Submodule.Quotient.mk_eq_zero r.realWords).mp
    change r.realWords.mkQ (_ + _) = 0
    rw [map_add,r.shot_family,← r.family_apply]
    exact LinearMap.congr_fun hv _)

theorem at_most_one (p : Contact r b u) (sm : finrank ℂ r.simult ≤ 13)
    (l : LinearIndependent ℂ (squares r b))
    (o : Outside (Minor.walls r.F) r.y) (k : Sharp r.F z) (nz : z ≠ 0)
    (m : z ∈ domain r.y b) (e : Entire r b) :
    finrank ℂ (r.onPlane b) = 1 := by
  have h : line u ≤ r.onPlane b := (Submodule.span_singleton_le_iff_mem _ _).mpr p.on
  have eq : r.onPlane b = line u := by
    apply le_antisymm _ h
    intro C hc
    by_contra ne
    have nc : C ≠ 0 := fun w => ne (w ▸ Submodule.zero_mem _)
    have inj := entire_inj e p.free
    apply mismatch p.cov sm p.free p.on hc p.physical l o k nz m
    refine ⟨p.inj,inj _ hc nc,?_⟩
    intro t x b
    have a : C - t • u ≠ 0 :=
      fun z => ne (Submodule.mem_span_singleton.mpr ⟨_,(sub_eq_zero.mp z).symm⟩)
    apply inj _ ((r.onPlane _).sub_mem hc ((r.onPlane _).smul_mem _ p.on)) a
    rw [map_zero,shot_apply,Submodule.coe_sub,Submodule.coe_smul,map_sub,map_smul]
    exact sub_eq_zero.mpr b
  rw [eq]
  exact finrank_span_singleton p.ne

end Rank41.Minor

#print axioms Rank41.Minor.at_most_one
