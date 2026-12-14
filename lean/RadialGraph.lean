import RadialDimensions
import RowCapacity

/-! # A single row lift and its eigenvector obstruction -/

noncomputable section
namespace Rank41.Radial
open Module Matrix Rank41.Incidence
variable {n : ℕ} (r : Radial n)


theorem dim_pair_le :
    finrank ℂ r.pairSpace ≤ 3 * finrank ℂ r.H := by
  have h : r.pairSpace ≤ rowsIn r.H ⊓ r.U := fun _ h => ⟨r.pair_to_H h,r.pair_le h⟩
  exact (Submodule.finrank_mono h).trans (row_capacity r.H r.g.toFrame.right_ne)

theorem block_mem (full : 3 * finrank ℂ r.H ≤ finrank ℂ r.pairSpace)
    {z : V} (hz : r.y ⬝ᵥ z = 0) (w : r.H) : vecMulVec z w.val ∈ r.pairSpace := by
  have h : r.pairSpace ≤ rowsIn r.H ⊓ r.U := fun _ h => ⟨r.pair_to_H h,r.pair_le h⟩
  have eq := Submodule.eq_of_le_of_finrank_le h
    ((row_capacity r.H r.g.toFrame.right_ne).trans full)
  rw [eq]
  exact ⟨outer_rows _ w.property,show vecMul r.y (vecMulVec z w.val) = 0 by
    rw [vecMul_vecMulVec,hz,zero_smul]⟩

theorem lift_exists (gr : r.Graph) :
    ∃ Z : r.H →ₗ[ℂ] V, ∀ w : r.H, (w.val,Z w) ∈ r.E := by
  have h (w : r.H) : ∃ u, (w.val,u) ∈ r.E := (r.H_mem _).mp w.property
  choose Z hz using h
  refine ⟨⟨⟨Z,?_⟩,?_⟩,hz⟩
  · intro a b
    exact gr.unique (hz (a+b)) (r.E.add_mem (hz a) (hz b))
  · intro t a
    exact gr.unique (hz (t • a)) (r.E.smul_mem t (hz a))

theorem outer_mate (gr : r.Graph) {z w t : V} (hz : vecMulVec z w ∈ r.pairSpace)
    (pair : (w,t) ∈ r.E) : send r.F r.X (vecMulVec z t) = send r.F r.P (vecMulVec z w) := by
  obtain ⟨C,eq⟩ := (r.pair_mem _).mp hz
  have id : C = vecMulVec z t := by
    ext i j
    have m := r.paired_rows eq (Pi.single i 1)
    rw [vecMul_vecMulVec,single_dotProduct,one_mul,single_vecMul,one_smul] at m
    have f : C.row i = z i • t := gr.unique m (r.E.smul_mem (z i) pair)
    exact congrFun f j
  rw [← id,eq]

theorem no_eigen_pair (gr : r.Graph) {w : V} {μ : ℂ} (pair : (w,μ • w) ∈ r.E)
    (z : V) (hz : vecMulVec z w ∈ r.pairSpace) (hne : vecMulVec z w ≠ 0) : False := by
  have eq := r.outer_mate gr hz pair
  rw [vecMulVec_smul,map_smul] at eq
  exact no_scalar r.correct r.g.detects r.pure.independent _ hne μ eq.symm

theorem graph_cap (gr : r.Graph) : finrank ℂ r.pairSpace ≤ 9 := by
  by_contra! large
  have a := r.dim_pair_le
  have eq : r.H = ⊤ := by
    apply Submodule.eq_of_le_of_finrank_le le_top
    rw [finrank_top]
    have f : finrank ℂ V = 4 := by simp [V,V4]
    omega
  obtain ⟨Z,hZ⟩ := r.lift_exists gr
  let L := Z.comp (LinearMap.id.codRestrict r.H (fun u => by rw [eq]; trivial))
  obtain ⟨μ,hμ⟩ := Module.End.exists_eigenvalue L
  obtain ⟨w,hw⟩ := hμ.exists_hasEigenvector
  have e : (w,μ • w) ∈ r.E := by
    rw [← hw.apply_eq_smul]
    exact hZ ⟨w,by rw [eq]; trivial⟩
  obtain ⟨z,hz,hn⟩ := large_meets_line r.g.toFrame.right_ne _ r.pair_le large hw.2
  exact r.no_eigen_pair gr e z hz hn

theorem full_injective (gr : r.Graph) (full : 3 * finrank ℂ r.H ≤ finrank ℂ r.pairSpace)
    (Z : r.H →ₗ[ℂ] V) (hZ : ∀ w : r.H, (w.val,Z w) ∈ r.E) (μ : ℂ) :
    Function.Injective (Z - μ • r.H.subtype) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro w eq
  change Z w - μ • w.val = 0 at eq
  have e := hZ w
  rw [sub_eq_zero.mp eq] at e
  have notbot : perp r.y ≠ ⊥ := by
    intro hb
    have d := perp_dim r.g.toFrame.right_ne
    rw [hb,finrank_bot] at d
    contradiction
  obtain ⟨z,hz,nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot notbot
  by_contra hw
  have nw : w.val ≠ 0 := fun h => hw (Subtype.ext h)
  exact r.no_eigen_pair gr e z (r.block_mem full (z := z) hz w) (vecMulVec_ne_zero nz nw)

end Rank41.Radial

#print axioms Rank41.Radial.outer_mate
#print axioms Rank41.Radial.no_eigen_pair
#print axioms Rank41.Radial.graph_cap
#print axioms Rank41.Radial.full_injective
