import Carrier
import TwoSided

/-! # A second column outside the chosen hyperplane -/

noncomputable section
namespace Rank41.Restriction
open Module Matrix Rank41.Incidence

open CoefficientRankSum RectangularCompletion


variable {ι : Type} [Fintype ι] {F : Square ℂ ι} {D H : Submodule ℂ V}

variable {T : Submodule ℂ Mat4} {z y w : V}

open Pencil

def walls (F : Square ℂ ι) (j : Finset ι × Fin 5) : Submodule ℂ V :=
  ann (Submodule.span ℂ {a : V | j.2.val ≤ finrank ℂ (fiber (freeInputs F j.1) a)})

omit [Fintype ι] in
theorem second_fiber (o : Outside (walls F) y) (s : Finset ι) (nz : z ≠ 0) :
    ∃ w : V, y ⬝ᵥ w ≠ 0 ∧ finrank ℂ (fiber (freeInputs F s) z) ≤
      finrank ℂ (fiber (freeInputs F s) w) := by
  let k := finrank ℂ (fiber (freeInputs F s) z)
  have a : k < 5 := Nat.lt_succ_of_le ((fiber (freeInputs F s) z).finrank_le.trans dimV.le)
  let i := (s,(⟨k,a⟩ : Fin 5))
  by_contra! no
  have m : y ∈ walls F i := by
    apply ann_iff.mpr
    suffices Submodule.span ℂ {b : V | k ≤ finrank ℂ (fiber (freeInputs F s) b)} ≤ perp y from
      fun _ h => this h
    apply Submodule.span_le.mpr
    intro b hb
    exact show y ⬝ᵥ b = 0 from by_contradiction fun e => (not_lt.mpr hb) (no b e)
  apply nz
  apply dot_tests
  intro b
  have h : b ∈ walls F i := by rw [o i m]; trivial
  exact ann_iff.mp h _ (Submodule.subset_span (show k ≤ k from le_rfl))

theorem not_ray (hy : y ⬝ᵥ z = 0) (hw : y ⬝ᵥ w ≠ 0) : w ∉ ray z := by
  intro m
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp m
  exact hw (by rw [dotProduct_smul,hy,smul_zero])

theorem two_carrier (hz : z ∈ carrier T) (hw : w ∈ carrier T) (nz : z ≠ 0) (nw : w ∉ ray z) :
    finrank ℂ (ray z ⊔ ray w : Submodule ℂ V) = 2 ∧
    (ray z ⊔ ray w : Submodule ℂ V) ≤ carrier T := by
  have d := Submodule.finrank_lt_finrank_of_lt
    (show ray z < ray z ⊔ ray w from lt_of_le_of_ne le_sup_left
      (fun e => nw (e.symm ▸ (show w ∈ ray z ⊔ ray w from Submodule.mem_sup_right (in_ray _)))))
  have b := dim_plane z w
  have a : finrank ℂ (ray z) = 1 := finrank_span_singleton nz
  exact ⟨by omega,sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hz)
    ((Submodule.span_singleton_le_iff_mem _ _).mpr hw)⟩

abbrev sectionAt (T : Submodule ℂ Mat4) (E : Submodule ℂ V) := T ⊓ columnsIn E

theorem section_size (T : Submodule ℂ Mat4) (nz : z ≠ 0) (nw : w ∉ ray z) :
    finrank ℂ (fiber T z) + finrank ℂ (fiber T w) ≤
      finrank ℂ (sectionAt T (ray z ⊔ ray w)) := by
  obtain ⟨a,b,h⟩ := tests nz nw
  let L := ((rowOuter z).domRestrict (fiber T z)).coprod
    ((rowOuter w).domRestrict (fiber T w))
  have nj : Function.Injective L := by
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨u,v⟩ m
    change vecMulVec z u.val + vecMulVec w v.val = 0 at m
    have i := congrArg (vecMul a) m
    have j := congrArg (vecMul b) m
    rw [vecMul_add,vecMul_vecMulVec,vecMul_vecMulVec,h.ad,h.nd,one_smul,zero_smul,
      add_zero,vecMul_zero] at i
    rw [vecMul_add,vecMul_vecMulVec,vecMul_vecMulVec,h.ae,h.ne,zero_smul,one_smul,
      zero_add,vecMul_zero] at j
    exact Prod.ext (Subtype.ext i) (Subtype.ext j)
  have l : LinearMap.range L ≤ sectionAt T (ray z ⊔ ray w) := by
    rintro _ ⟨⟨u,v⟩,rfl⟩
    exact ⟨T.add_mem u.property v.property,Submodule.add_mem _
      (outer_columns (Submodule.mem_sup_left (in_ray z)) _)
      (outer_columns (Submodule.mem_sup_right (in_ray w)) _)⟩
  have k := Submodule.finrank_mono l
  rw [LinearMap.finrank_range_of_inj nj,finrank_prod] at k
  exact k

end Rank41.Restriction

#print axioms Rank41.Restriction.second_fiber
#print axioms Rank41.Restriction.section_size
