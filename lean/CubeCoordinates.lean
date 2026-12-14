import SelectPair

/-! # Coordinates for equality in the coefficient rank sum -/

noncomputable section
namespace Rank41.Wide
open Module Matrix Rank41.Incidence

open CoefficientRankSum RectangularCompletion

open Triangular
variable {ι : Type} [Fintype ι] (F : Square ℂ ι)


def front (i : ι) : Cube →ₗ[ℂ] V :=
  LinearMap.pi fun j => (LinearMap.applyₗ (Pi.single j 1 : V)).comp (part F i (first F i))

omit [Fintype ι] in
theorem front_dot (i : ι) (X : Cube) (u : V) :
    u ⬝ᵥ front F i X = signal F i ((first F i).transpose *ᵥ u) X := by
  let f := part F i (first F i) X
  have eq : u = ∑ j, u j • (Pi.single j (1 : ℂ) : V) := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  change u ⬝ᵥ (fun j => f (Pi.single j 1)) = f u
  conv_rhs => rw [eq,map_sum]
  simp [dotProduct]

omit [Fintype ι] in
theorem front_mem (i : ι) (X : Cube) : front F i X ∈ cols (first F i) := by
  apply (col_annihilator _ _).mpr
  intro v hv
  rw [dotProduct_comm,front_dot,mulVec_transpose,hv,signal,LinearMap.comp_apply,swap_zero,map_zero]

abbrev Pool := ∀ i, cols (first F i)

def encode : Cube →ₗ[ℂ] Pool F :=
  LinearMap.pi fun i => (front F i).codRestrict _ (front_mem F i)

theorem readback (h : Correct F) (X : Cube) (u : V) :
    X u = ∑ i, (u ⬝ᵥ (encode F X i).val) • second F i := by
  rw [flatten F h X u]
  apply Finset.sum_congr rfl
  intro i _
  rw [← front_dot]
  rfl

theorem encode_inj (h : Correct F) : Function.Injective (encode F) := by
  intro X Y e
  apply LinearMap.ext
  intro u
  rw [readback F h X u,readback F h Y u,e]

theorem encode_onto (h : Correct F) (small : ∑ i, (first F i).rank ≤ 64) :
    Function.Surjective (encode F) := by
  have e : finrank ℂ (Pool F) = ∑ i, (first F i).rank := by unfold Pool; rw [finrank_pi_fintype]; rfl
  have d := le_antisymm (LinearMap.finrank_le_finrank_of_injective (encode_inj F h))
    (e.le.trans (small.trans dim_cube.ge))
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank d).mp (encode_inj F h)

def blade (w : V) (B : Mat4) : Cube := (dotLeft w).smulRight B

theorem blade_apply (w : V) (B : Mat4) (u : V) :
    blade w B u = (u ⬝ᵥ w) • B := by rw [dotProduct_comm]; rfl

theorem swap_blade (w : V) (B : Mat4) (v : V) :
    swap v (blade w B) = vecMulVec w (vecMul v B) := by
  apply Matrix.vecMul_injective
  funext u
  change vecMul u (swap v _) = vecMul u _
  rw [swap_dot,blade_apply,vecMul_smul,vecMul_vecMulVec]

omit [Fintype ι] in
theorem blade_front (w : V) (B : Mat4) (j : ι) :
    front F j (blade w B) = (first F j) *ᵥ B *ᵥ (F.output j).transpose *ᵥ w := by
  apply sub_eq_zero.mp
  apply dot_tests
  intro u
  rw [dotProduct_sub,front_dot,signal,LinearMap.comp_apply,swap_blade,pairing_outer,
    dotProduct_mulVec w,← mulVec_transpose,dotProduct_comm,sub_eq_zero,
    dotProduct_mulVec u,mulVec_transpose (first F j),← dotProduct_mulVec]

end Rank41.Wide

#print axioms Rank41.Wide.encode_onto
#print axioms Rank41.Wide.blade_front
