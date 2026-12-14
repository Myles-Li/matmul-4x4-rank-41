import GenericColumn

/-! # An incidence point regular in both sets of variables -/

noncomputable section
namespace Rank41.Pencil
open Module Matrix Rank41.Incidence

open CoefficientRankSum RectangularCompletion


abbrev ray (u : V) := Submodule.span ℂ {u}
theorem in_ray (u : V) : u ∈ ray u := Submodule.subset_span (Set.mem_singleton _)

theorem dim_ray (u : V) : finrank ℂ (ray u) ≤ 1 := by
  classical
  simpa [ray] using finrank_span_le_card (R := ℂ) ({u} : Set V)

theorem dim_plane (u v : V) : finrank ℂ (ray u ⊔ ray v : Submodule ℂ V) ≤ 2 :=
  ((ray u).finrank_add_le_finrank_add_finrank (ray v)).trans (Nat.add_le_add (dim_ray _) (dim_ray _))

variable {A N : LabelRead} {y : V}

abbrev space (A N : LabelRead) (y : V) :=
  LinearMap.ker ((evalCol A y).prod (evalCol N y))

theorem space_mem {x : V} (hx : x ∈ space A N y) :
    A (vecMulVec x y) = 0 ∧ N (vecMulVec x y) = 0 :=
  ⟨congrArg Prod.fst (show ((evalCol A y).prod (evalCol N y)) x = (0,0) from hx),
   congrArg Prod.snd (show ((evalCol A y).prod (evalCol N y)) x = (0,0) from hx)⟩

theorem space_intro {x : V} (hx : A (vecMulVec x y) = 0) (hn : N (vecMulVec x y) = 0) :
    x ∈ space A N y := Prod.ext hx hn

theorem col_inside {T : Mat4} (h : ∀ x ∈ space A N y, T.transpose *ᵥ x = 0) :
    cols T ≤ ray (entries A *ᵥ y) ⊔ ray (entries N *ᵥ y) := by
  rintro _ ⟨w,rfl⟩
  by_contra bad
  obtain ⟨x,n,g⟩ := separate_vec bad
  have a : A (vecMulVec x y) = 0 := by
    rw [read_outer,dotProduct_comm]
    exact g _ (Submodule.mem_sup_left (in_ray _))
  have b : N (vecMulVec x y) = 0 := by
    rw [read_outer,dotProduct_comm]
    exact g _ (Submodule.mem_sup_right (in_ray _))
  apply n
  change (T *ᵥ w) ⬝ᵥ x = 0
  rw [dotProduct_comm,dotProduct_mulVec,← mulVec_transpose,h _ (space_intro a b),zero_dotProduct]

theorem nice_chart (p : Nice A N) : ∃ x y, Chart A N x y := by
  obtain ⟨y,a⟩ := generic p
  let X := space A N y
  let f := (entries A).transpose.mulVecLin.domRestrict X
  let g := (entries N).transpose.mulVecLin.domRestrict X
  have z (x : X) (hx : f x = 0) : g x = 0 :=
    a.kernel x.val hx (space_mem x.property).2
  have ns (c : ℂ) : ¬ ∀ x, g x = c • f x := by
    intro h
    let T := entries N - c • entries A
    have sub : cols T ≤ ray (entries A *ᵥ y) ⊔ ray (entries N *ᵥ y) := by
      apply col_inside
      intro x hx
      rw [show T = _ - _ from rfl,Matrix.transpose_sub,Matrix.transpose_smul,sub_mulVec,
        smul_mulVec,sub_eq_zero]
      exact h ⟨x,hx⟩
    have ub := dim_plane (entries A *ᵥ y) (entries N *ᵥ y)
    have eq := Submodule.eq_of_le_of_finrank_le sub (ub.trans (p.diff c))
    apply a.away c ((Submodule.finrank_mono sub).trans ub)
    change entries A *ᵥ y ∈ cols T
    rw [eq]
    exact Submodule.mem_sup_left (in_ray _)
  obtain ⟨x,d,e,t⟩ := independent f g z ns
  have r := space_mem x.property
  exact ⟨x.val,y,r.1,r.2,a.col,d,e,row_tests t⟩

end Rank41.Pencil

#print axioms Rank41.Pencil.nice_chart
