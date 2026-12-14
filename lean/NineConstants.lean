import NineLinear

/-! # Weak evaluations modulo constant first inputs -/

noncomputable section
namespace Rank41.Nine
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv
open CoefficientRankSum RectangularCompletion

variable {r s : Radial 40} {t : Twv.Frame r}


namespace Model
variable (m : Model t)
theorem pairing (x : X) (M : firstSlot r) (l : DualX) (u : V) :
    u ⬝ᵥ m.evaluation (simple x M) l = l (m.T (vecMul u M.val) x) := by
  rw [m.eval_simple,LinearMap.sum_apply,dotProduct_sum]
  conv_rhs => rw [← coord_sum (vecMul u M.val),map_sum,LinearMap.sum_apply,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [simple_apply,dotProduct_smul,dotProduct_mulVec,map_smul,LinearMap.smul_apply,
    map_smul,smul_eq_mul,smul_eq_mul,mul_comm]
  simp [Seven.axis]


def constant : Mat4 →ₗ[ℂ] DualX →ₗ[ℂ] V :=
  ∑ i, (simple (m.T (Seven.axis i) m.z)).comp (atCol (Seven.axis i))

theorem constant_eq (M : firstSlot r) : m.evaluation (simple m.z M) = m.constant M.val := by
  rw [m.eval_simple];rfl

def weak : Submodule ℂ (Source r) := (LinearMap.range m.constant).comap m.evaluation

theorem weak_gap : finrank ℂ (m.weak.map m.evaluation) ≤
    finrank ℂ ((firstSlot r).map m.constant) + 2 := by
  have l : m.weak.map m.evaluation ≤ LinearMap.range m.constant := by
    rintro _ ⟨f,h,rfl⟩
    exact h
  have a := balance (firstSlot r) m.constant
  have b := m.constant.finrank_range_add_finrank_ker
  have c := Submodule.finrank_mono (show firstSlot r ⊓ LinearMap.ker m.constant ≤
    LinearMap.ker m.constant from inf_le_right)
  rw [first_dim] at a
  rw [dimM] at b
  exact (Submodule.finrank_mono l).trans
    ((show ∀ a b d e : ℕ, a+b=14 → d+e=16 → b≤e → d≤a+2 by intros;omega) _ _ _ _ a b c)

theorem constant_pair (M : Mat4) (l : DualX) (u : V) :
    u ⬝ᵥ m.constant M l = l (m.linear (vecMul u M)) := by
  rw [constant,LinearMap.sum_apply,LinearMap.sum_apply,dotProduct_sum]
  conv_rhs => rw [← coord_sum (vecMul u M),map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  change u ⬝ᵥ (l (m.T (Seven.axis i) m.z) • (M *ᵥ Seven.axis i)) = _
  rw [dotProduct_smul,dotProduct_mulVec,map_smul,map_smul,m.linear_at,smul_eq_mul,smul_eq_mul,mul_comm]
  simp [Seven.axis]

theorem weak_simple (d : Section r s t) (k : RegularAt r.F r.y) (x : X) (M : firstSlot r)
    (h : ∀ u, m.p x (vecMul u M.val) = 0) : simple x M ∈ m.weak := by
  have q (i : Fin 4) : m.T (vecMul (Seven.axis i) M.val) x ∈ LinearMap.range m.linear := by
    rw [m.linear_eq d k,LinearMap.mem_ker,m.reduce_shift,h]
  choose b e using q
  let N : Mat4 := Matrix.of b
  refine ⟨N,LinearMap.ext fun l => ?_⟩
  funext i
  have a := m.constant_pair N l (Seven.axis i)
  have j := m.pairing x M l (Seven.axis i)
  have u : vecMul (Seven.axis i) N = b i := by
    funext j
    simp [Seven.axis,N,vecMul]
  rw [u,e] at a
  simpa only [Seven.axis,single_dotProduct,one_mul] using a.trans j.symm

end Model

end Rank41.Nine

#print axioms Rank41.Nine.Model.weak_gap
#print axioms Rank41.Nine.Model.weak_simple
