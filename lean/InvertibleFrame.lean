import CommonFactor
import ActiveWords
import ReflectSquare

/-! # Incidence through an invertible read -/

noncomputable section
namespace Rank41
open Module Matrix Rank41.Incidence

open CoefficientRankSum RectangularCompletion


theorem avoid_two {X : Type} [AddCommGroup X] [Module ℂ X]
    {P Q : Submodule ℂ X} (hp : P ≠ ⊤) (hq : Q ≠ ⊤) : ∃ x : X, x ∉ P ∧ x ∉ Q := by
  let s : Bool → Submodule ℂ X := fun b => if b then P else Q
  have nz : ∀ b, s b ≠ ⊤ := by rintro (_|_) <;> simp [s,hp,hq]
  obtain ⟨x,hx⟩ := Submodule.exists_forall_notMem_of_forall_ne_top s nz
  exact ⟨x,hx true,hx false⟩

theorem virtual_three (A : Mat4) (r : A.rank = 4) {u : V} (hu : u ≠ 0) :
    ∃ w : V, (A - vecMulVec u w).rank = 3 := by
  obtain ⟨z,hz⟩ := high_range A r u
  have nz : z ≠ 0 := by rintro rfl; exact hu (hz.symm.trans (map_zero _))
  obtain ⟨w,hw⟩ := normalized_dot nz
  let B := A - vecMulVec u w
  have e : z ∈ LinearMap.ker B.mulVecLin := by
    change (A - vecMulVec u w) *ᵥ z = 0
    rw [sub_mulVec,outer_apply,dotProduct_comm,hw,one_smul,sub_eq_zero]
    exact hz
  have c := ker_dim B
  have p := Submodule.finrank_mono ((Submodule.span_singleton_le_iff_mem _ _).mpr e)
  rw [finrank_span_singleton nz] at p
  have t := matrix_rank_add B (vecMulVec u w)
  rw [show B + vecMulVec u w = A from sub_add_cancel _ _] at t
  have f := Matrix.rank_vecMulVec_le u w
  exact ⟨w,show B.rank = 3 by omega⟩

theorem independent_test {a b : V} (h : b ∉ Submodule.span ℂ {a}) :
    ∃ v : V, v ⬝ᵥ a = 0 ∧ v ⬝ᵥ b = 1 := by
  obtain ⟨v,nv,g⟩ := separate_vec h
  have z := g a (Submodule.subset_span (Set.mem_singleton a))
  refine ⟨(b ⬝ᵥ v)⁻¹ • v,?_,?_⟩
  · rw [dotProduct_comm,dotProduct_smul,z,smul_zero]
  · rw [dotProduct_comm,dotProduct_smul,smul_eq_mul,inv_mul_cancel₀ nv]

theorem step_four (A : LabelRead) (h : (entries A).rank = 4) {x : V} (hx : x ≠ 0) :
    ∃ c : V, A (vecMulVec x c) ≠ 0 := by
  obtain ⟨u,hu⟩ := normalized_dot hx
  obtain ⟨c,hc⟩ := high_range (entries A) h u
  refine ⟨c,?_⟩
  rw [read_outer,show entries A *ᵥ c = u from hc,hu]
  exact one_ne_zero

variable {ι : Type} [Fintype ι] (F : Square ℂ ι) {i j : ι}

omit [Fintype ι] in
theorem invertible_frame (r : (first F i).rank = 4) (y b : V)
    (hy : first F i *ᵥ y ≠ 0) (hb : F.left i (vecMulVec b y) = 0)
    (hn : F.left j (vecMulVec b y) ≠ 0) :
    ∃ x d e c, Frame (F.left i) (F.left j) x y d e c := by
  let f := evalCol (F.left i) y
  let g := evalCol (F.left j) y
  obtain ⟨z,hz⟩ := normalized_dot hy
  have fz : f z = 1 := by
    change F.left i (vecMulVec z y) = _
    rw [read_outer,dotProduct_comm]
    exact hz
  let e := (g b)⁻¹ • b
  have fe : f e = 0 := by rw [show e = _ • _ from rfl,map_smul,show f b = 0 from hb,smul_zero]
  have ge : g e = 1 := by rw [show e = _ • _ from rfl,map_smul,smul_eq_mul,inv_mul_cancel₀ (show g b ≠ 0 from hn)]
  obtain ⟨x,fx,gx,_,nx⟩ := common_zero_three f g 0
  obtain ⟨c,hc⟩ := step_four (F.left i) r nx
  refine ⟨x,z - g z • e,e,c,fx,gx,?_,?_,fe,ge,hc⟩
  · change f _ = _
    rw [map_sub,map_smul,fe,fz,smul_zero,sub_zero]
  · change g _ = _
    rw [map_sub,map_smul,ge,smul_eq_mul,mul_one,sub_self]

end Rank41

#print axioms Rank41.virtual_three
#print axioms Rank41.invertible_frame
