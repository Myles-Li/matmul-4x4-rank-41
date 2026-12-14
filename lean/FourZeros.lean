import Lower35

/-! # Four-coordinate deletion with a nondecomposable read -/

noncomputable section
namespace Rank41
open Module Matrix Rank41.Incidence

variable {ι : Type*} [Fintype ι] {F : Square ℂ ι} {i j : ι} {x y d e c : V}

omit [Fintype ι] in
theorem pivot_correction (g : Frame (F.left i) (F.left j) x y d e c) (z : V) :
    ∃ L, F.left i L = 1 ∧ ∀ v : V, L * vecMulVec z v = 0 := by
  by_cases h : y ⬝ᵥ z = 0
  · exact ⟨vecMulVec d y,g.ad,fun v => by
      rw [vecMulVec_mul,vecMul_vecMulVec,h,zero_smul,vecMulVec_zero]⟩
  let b := c - ((c ⬝ᵥ z) / (y ⬝ᵥ z)) • y
  have hz : b ⬝ᵥ z = 0 := by
    rw [show b = _ - _ from rfl,sub_dotProduct,smul_dotProduct,smul_eq_mul,
      div_mul_cancel₀ _ h,sub_self]
  refine ⟨(F.left i (vecMulVec x c))⁻¹ • vecMulVec x b,?_,fun v => ?_⟩
  · unfold b
    rw [map_smul,vecMulVec_sub,vecMulVec_smul,map_sub,map_smul,g.ax,smul_zero,sub_zero,
      smul_eq_mul,inv_mul_cancel₀ g.step]
  · rw [Matrix.smul_mul,vecMulVec_mul,vecMul_vecMulVec,hz,zero_smul,vecMulVec_zero,smul_zero]

theorem four_fill (h : Correct F) (g : Frame (F.left i) (F.left j) x y d e c)
    (s : Finset ι) (hi : i ∈ s) (hs : s.card ≤ 4) (M : M4 ℂ) :
    ∃ w, out F w = M ∧ ∀ k ∈ s, w k = 0 := by
  classical
  induction M using Matrix.induction_on with
  | h_add P Q hp hq =>
    obtain ⟨u,hu,pu⟩ := hp
    obtain ⟨v,hv,pv⟩ := hq
    exact ⟨u+v,by rw [map_add,hu,hv],fun k hk => by simp [pu k hk,pv k hk]⟩
  | h_std_basis a b t =>
    let u : V := Pi.single a 1
    let v : V := Pi.single b 1
    let D : V →ₗ[ℂ] (↥(s.erase i) → ℂ) := LinearMap.pi fun k => evalCol (F.right k) v
    have size : (s.erase i).card < 4 := by rw [Finset.card_erase_of_mem hi]; omega
    have hn : LinearMap.ker D ≠ ⊥ :=
      LinearMap.ker_ne_bot_of_finrank_lt (by rw [finrank_pi, Fintype.card_coe]; simpa [V,V4] using size)
    obtain ⟨z,hz,zne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
    obtain ⟨w,hw⟩ := normalized_dot zne
    rw [dotProduct_comm] at hw
    obtain ⟨L,hL,ls⟩ := pivot_correction g z
    let P := vecMulVec u w
    let A := P - F.left i P • L
    refine ⟨t • send F A (vecMulVec z v),?_,?_⟩
    · rw [map_smul,recover _ h]
      unfold A P
      rw [Matrix.sub_mul,Matrix.smul_mul,ls,smul_zero,sub_zero,vecMulVec_mul,
        vecMul_vecMulVec,hw,one_smul]
      unfold u v
      rw [unit_outer,Matrix.smul_single,smul_eq_mul,mul_one]
    · intro k hk
      by_cases e : k = i
      · subst k
        simp [A,hL]
      · have eq : F.right k (vecMulVec z v) = 0 :=
          congrFun (LinearMap.mem_ker.mp hz) ⟨k,Finset.mem_erase.mpr ⟨e,hk⟩⟩
        simp [eq]

open scoped Classical in
def zeros (F : Square ℂ ι) (X : M4 ℂ) : Finset ι :=
  Finset.univ.filter (fun k => F.left k X = 0)

@[simp] theorem mem_zeros (X : M4 ℂ) (k : ι) :
    k ∈ zeros F X ↔ F.left k X = 0 := by simp [zeros]

theorem few_zeros (h : Correct F) (g : GeneralPoint F i j x y d e c)
    (hn : Fintype.card ι ≤ 36) : (zeros F (vecMulVec x y)).card ≤ 3 := by
  classical
  let s := zeros F (vecMulVec x y)
  have hi : i ∈ s := (mem_zeros _ _).mpr g.ax
  by_contra! big
  have size : 3 ≤ (s.erase i).card := by
    rw [Finset.card_erase_of_mem hi]
    change 3 < s.card at big
    omega
  obtain ⟨u,hu,cu⟩ := Finset.exists_subset_card_eq size
  have nu : i ∉ u := fun hi => (Finset.mem_erase.mp (hu hi)).1 rfl
  have c4 : (insert i u).card = 4 := by simp [nu,cu]
  have sil : Silent F (vecMulVec x y) (insert i u) := by
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl | z
    · exact g.ax
    · exact (mem_zeros _ _).mp (Finset.mem_erase.mp (hu z)).2
  have dim := outKer_dim_of_fill F _ (four_fill h g.toFrame (insert i u)
    (Finset.mem_insert_self _ _) c4.le)
  have ub := gap_bound_of_dim h g.toFrame.left_ne g.toFrame.right_ne g.detects dim sil
  have lb := gap_ge_five h g sil
  omega

end Rank41

#print axioms Rank41.few_zeros
