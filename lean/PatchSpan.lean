import PatchPoint

/-! # Exactness and output span on the flat part of a patch -/

noncomputable section
namespace Rank41.Three
open Module Matrix Rank41.Incidence

open CoefficientRankSum RectangularCompletion

open Restriction Pencil Filter Topology


variable {n : ℕ} {F : Square ℂ (Fin n)} {i j : Fin n} {I : Finset (Fin n)} {β k : V}
    {x y d e c : V}

variable (p : Patch F I β k) (t : Placed F i j I β k x y d e c)

include p t
theorem live {M : Mat4} (h : M ∈ columnsIn (perp β)) (a : F.left i M = 0) :
    Respects F (vecMulVec x y) M := by
  intro r b
  by_cases u : r ∈ I
  · exact p.off r u M h
  have z : ¬ Independent F i r := fun v => t.keeps r u v b
  unfold Independent at z
  push Not at z
  obtain ⟨q,hq⟩ := z
  rw [hq,LinearMap.smul_apply,a,smul_zero]

theorem general : GeneralPoint F i j x y d e c := by
  refine ⟨t.frame,t.good.det,?_⟩
  intro a b h g
  have ab : F.left j (vecMulVec a y) = 0 := by
    rw [tangent,map_add,p.off j t.last _ (outer_columns t.inside _),add_zero] at g
    exact g
  have zero := p.off j t.last _ (outer_columns (p.mem a) y)
  rw [projectV,sub_vecMulVec,smul_vecMulVec,map_sub,map_smul,ab,zero_sub,neg_eq_zero,
    smul_eq_mul] at zero
  have m : a ∈ perp β := (mul_eq_zero.mp zero).resolve_right t.hit
  exact live p t ((columnsIn (perp β)).add_mem (outer_columns m y)
    (outer_columns t.inside b)) h

theorem available (b : V) :
    ∃ M, Respects F (vecMulVec x y) M ∧
      ∀ B : Mat4, vecMul y B = 0 → M * B = vecMulVec d (vecMul b B) := by
  let u := F.left i (vecMulVec d b)
  let M := vecMulVec d b - u • vecMulVec d y
  refine ⟨M,live p t (Submodule.sub_mem _ (outer_columns t.third _)
      (Submodule.smul_mem _ _ (outer_columns t.third _))) ?_,?_⟩
  · rw [show M = _ - _ from rfl,map_sub,map_smul,t.frame.ad,smul_eq_mul,mul_one,sub_self]
  intro B hz
  rw [show M = _ - _ from rfl,Matrix.sub_mul,Matrix.smul_mul,vecMulVec_mul,vecMulVec_mul,
    hz,vecMulVec_zero,smul_zero,sub_zero]

theorem fills_flat {a : V} (ha : a ∈ perp β) (w : V) :
    ∃ z, out F z = vecMulVec a w ∧ ∀ l ∈ zeros F (vecMulVec x y), z l = 0 := by
  have far : c ∉ ray y := by
    intro m
    obtain ⟨v,hv⟩ := Submodule.mem_span_singleton.mp m
    apply t.frame.step
    rw [← hv,vecMulVec_smul,map_smul,t.frame.ax,smul_zero]
  obtain ⟨u,_,h⟩ := tests t.frame.right_ne far
  let v := F.left i (vecMulVec a y) / F.left i (vecMulVec x c)
  let M := vecMulVec a y - v • vecMulVec x c
  have m : F.left i M = 0 := by
    rw [show M = _ - _ from rfl,map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ t.frame.step,sub_self]
  have off := live p t (M := M) (Submodule.sub_mem _ (outer_columns ha _)
    (Submodule.smul_mem _ _ (outer_columns t.inside _))) m
  refine ⟨send F M (vecMulVec u w),?_,?_⟩
  · rw [recover _ p.correct,show M = _ - _ from rfl,Matrix.sub_mul,Matrix.smul_mul,
      vecMulVec_mul,vecMul_vecMulVec,vecMulVec_mul,vecMul_vecMulVec,dotProduct_comm y u,
      dotProduct_comm c u,h.ad,h.nd,one_smul,zero_smul,vecMulVec_zero,smul_zero,sub_zero]
  intro l hl
  rw [send_apply,off l ((mem_zeros _ _).mp hl),zero_mul]

theorem fills_extra (w : V) :
    ∃ z, out F z = vecMulVec k w ∧ ∀ l ∈ zeros F (vecMulVec x y), z l = 0 := by
  obtain ⟨z,o,m⟩ := p.extra w
  refine ⟨z,o,fun l hl => ?_⟩
  by_contra a
  obtain ⟨u,j₀,q⟩ := m l a
  apply t.keeps l u _ ((mem_zeros _ _).mp hl)
  intro v h
  have nv : v ≠ 0 := by rintro rfl; exact j₀ (h.trans (zero_smul _ _))
  rw [h,map_smul,matrix_rank_smul nv] at q
  exact Nat.not_le.mpr t.high q

theorem fills : ∀ B, ∃ z, out F z = B ∧ ∀ l ∈ zeros F (vecMulVec x y), z l = 0 := by
  intro B
  induction B using Matrix.induction_on with
  | h_add A B ha hb =>
    obtain ⟨u,h₁,n₁⟩ := ha
    obtain ⟨v,h₂,n₂⟩ := hb
    exact ⟨u+v,by rw [map_add,h₁,h₂],fun l h => by simp [n₁ l h,n₂ l h]⟩
  | h_std_basis a b c =>
    let u : V := Pi.single a 1
    let w : V := Pi.single b 1
    obtain ⟨z,hz,nz⟩ := fills_flat p t (p.mem u) w
    obtain ⟨r,hr,nr⟩ := fills_extra p t w
    refine ⟨c • (z + (β ⬝ᵥ u) • r),?_,fun l h => by simp [nz l h,nr l h]⟩
    rw [map_smul,map_add,map_smul,hz,hr,projectV,sub_vecMulVec,smul_vecMulVec,sub_add_cancel]
    unfold u w
    rw [unit_outer,Matrix.smul_single,smul_eq_mul,mul_one]

end Rank41.Three

#print axioms Rank41.Three.general
#print axioms Rank41.Three.available
#print axioms Rank41.Three.fills
