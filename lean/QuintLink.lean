import QuintNodes

/-! # Relations between a test and its successor -/

noncomputable section
namespace Rank41.Radial.Quint
open Module Matrix Rank41.Incidence Restriction Pencil
open CoefficientRankSum RectangularCompletion

variable {r s : Radial 40}


def Link (r : Radial 40) (u v : V) :=
  ∀ C ∈ r.firstPanel, ∀ b, u ⬝ᵥ (r.nextTest C *ᵥ b) = v ⬝ᵥ (C *ᵥ b)

theorem canonical (r : Radial 40) : Link r r.x r.p := by
  intro C m b
  let B := vecMulVec r.v b
  have h : send r.F r.X B ∈ r.activeSpace :=
    (Rank41.off_iff _ _).mpr (r.off_send (fun _ l => l) _)
  have k := r.step_test m h
  rwa [recover _ r.correct,r.decode_x _ (r.g.pure_respects r.pure),
    Radial.X,vecMulVec_mul,vecMulVec_mul,show vecMul r.y B = b by
      rw [show B = vecMulVec r.v b from rfl,vecMul_vecMulVec,r.yv,one_smul],
    pairing_outer,pairing_outer] at k

theorem Link.reduce {u v : V} (l : Link r u v) (c : ℂ) :
    Link r (u - c • r.x) (v - c • r.p) := by
  intro C m b
  rw [sub_dotProduct,sub_dotProduct,smul_dotProduct,smul_dotProduct,
    l _ m b,canonical _ _ m b]

theorem Link.edge {u v h k : V} (l : Link r u v) (g : r.Covered) (e : (h,k) ∈ r.E)
    {M : Mat4} (m : M ∈ envelope r) : v ⬝ᵥ (M *ᵥ h) = u ⬝ᵥ (M *ᵥ k) := by
  obtain ⟨A,t,_,⟨B,p,rfl⟩,rfl⟩ := Submodule.mem_sup.mp m
  rw [add_mulVec,add_mulVec,dotProduct_add,dotProduct_add,← l _ t h,
    r.test_eval g t e,r.test_eval g p e,l _ p k]

namespace Case
variable (a : Case r s)
include a

theorem gap (c : ℂ) : 4 ≤ finrank ℂ (LinearMap.range (r.trim r.firstPanel c)) := by
  have h : (LinearMap.ker (r.trim r.firstPanel c)).map r.firstPanel.subtype ≤ r.nodes c := by
    rintro _ ⟨C,m,rfl⟩
    exact r.eigen_node le_rfl C.property (sub_eq_zero.mp m)
  have t := (Submodule.finrank_mono h).trans (a.group_size c)
  rw [Submodule.finrank_map_subtype_eq] at t
  have k := (r.trim r.firstPanel c).finrank_range_add_finrank_ker
  rw [a.counts.2.2.2.2] at k
  omega

theorem outside {h k : V} (m : (h,k) ∈ r.E) (n : h ∉ r.W) (c : ℂ)
    (z : k - c • h ∈ r.W) {u : V} (l : Link r u (c • u)) : u = 0 := by
  by_contra v
  let Y := LinearMap.range (r.trim r.firstPanel c)
  have col : Y ≤ columnsIn (perp u) := by
    rintro _ ⟨C,rfl⟩ b
    change u ⬝ᵥ ((r.nextTest C.val - c • C.val) *ᵥ b) = 0
    rw [sub_mulVec,smul_mulVec,dotProduct_sub,dotProduct_smul,l _ C.property,
      smul_dotProduct,sub_self]
  have e : r.W ⊔ ray h = r.H := by
    have i : r.W < r.W ⊔ ray h := lt_of_le_of_ne le_sup_left
      (fun t => n (t.ge (Submodule.mem_sup_right (in_ray h))))
    have q := Submodule.finrank_lt_finrank_of_lt i
    rw [a.counts.1] at q
    apply Submodule.eq_of_le_of_finrank_le (sup_le a.sub
      ((Submodule.span_singleton_le_iff_mem _ _).mpr ((r.H_mem _).mpr ⟨_,m⟩)))
    rw [a.three]
    exact q
  have row : Y ≤ rowsIn (ann r.H) := by
    rintro _ ⟨C,rfl⟩ b
    apply ann_iff.mpr
    rw [← e]
    suffices r.W ⊔ ray h ≤ LinearMap.ker (r.nextTest C.val - c • C.val).mulVecLin by
      intro w hw
      rw [← dotProduct_mulVec,show r.trim r.firstPanel c C *ᵥ w = 0 from this hw,dotProduct_zero]
    apply sup_le
    · intro w hw
      have p := a.rows C.property hw
      change (r.nextTest C.val - c • C.val) *ᵥ w = 0
      rw [sub_mulVec,smul_mulVec,p.1,p.2,smul_zero,sub_zero]
    apply (Submodule.span_singleton_le_iff_mem _ _).mpr
    change (r.nextTest C.val - c • C.val) *ᵥ h = 0
    rw [sub_mulVec,smul_mulVec,r.test_eval a.front.cov C.property m,← mulVec_smul,
      ← mulVec_sub,(a.rows C.property z).1]
  have g := (a.gap c).trans (block_bound _ _ Y col row)
  have t : finrank ℂ (ann r.H) = 1 := by have j := ann_dim r.H;rw [a.three] at j;omega
  rw [t,perp_dim v] at g
  contradiction

end Case

end Rank41.Radial.Quint

#print axioms Rank41.Radial.Quint.canonical
#print axioms Rank41.Radial.Quint.Case.outside
