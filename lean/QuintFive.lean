import QuintDirections

/-! # The five normalized tests form a basis -/

noncomputable section
namespace Rank41.Radial.Quint
open Module Matrix Rank41.Incidence Restriction Pencil
open CoefficientRankSum RectangularCompletion

variable {r s : Radial 40}

open Twv


variable {h k : V}

structure Five (r s : Radial 40) (h k : V) extends Independent r s h k where
  maximal : Maximal r.F r.y
  t : Fin 5 → ℂ
  u : Fin 5 → V
  v : Fin 5 → V
  distinct : Function.Injective t
  first_eval : ∀ i, v i ⬝ᵥ h = 1
  last_eval : ∀ i, v i ⬝ᵥ k = t i
  nz : ∀ i, u i ≠ 0
  single : ∀ i, vecMulVec (u i) (v i) ∈ r.nodes (t i)

theorem Independent.five_groups (a : Independent r s h k) (b : Maximal r.F r.y) :
    Nonempty (Five r s h k) := by
  obtain ⟨f,j,t⟩ := r.count_nodes a.simple 5 _ inf_le_left (a.stable a.general) a.second
  choose v l m g using (fun i => a.line_at (f i))
  choose C _ w p using t
  refine ⟨⟨a,b,f,fun i => C i *ᵥ h,v,j,l,m,?_,?_⟩⟩
  · intro i e
    exact p i ((g i (C i) (w i)).trans (by rw [e,zero_vecMulVec]))
  exact fun i => (g i (C i) (w i)) ▸ w i

namespace Five
variable (a : Five r s h k)

def basisTest (i : Fin 5) := vecMulVec (a.u i) (a.v i)

theorem nv (i : Fin 5) : a.v i ≠ 0 := by
  intro z
  have e := a.first_eval i
  rw [z,zero_dotProduct] at e
  exact zero_ne_one e

theorem seen (i : Fin 5) : a.u i ⬝ᵥ r.x ≠ 0 := by
  intro e
  have m : a.u i ∈ perp s.y := by
    change s.y ⬝ᵥ a.u i = 0
    rw [a.sy,dotProduct_comm,e]
  exact Bnd.no_node a.toMirror a.chosen a.other a.broad (z := ⟨_,m⟩)
    (a.nz i) (a.nv i) _ (a.single i)

theorem free : LinearIndependent ℂ a.basisTest := by
  rw [Fintype.linearIndependent_iff]
  intro c p i
  obtain ⟨j,n,w⟩ := r.output_separates
    (show a.basisTest i ≠ 0 from vecMulVec_ne_zero (a.nz i) (a.nv i))
  have g := congrArg (pairing (r.F.output j)) p
  rw [map_sum,Finset.sum_eq_single_of_mem i (Finset.mem_univ _),map_smul,
    smul_eq_mul,map_zero] at g
  · exact (mul_eq_zero.mp g).resolve_right w
  intro d _ e
  have z : pairing (r.F.output j) (a.basisTest d) = 0 := by
    by_contra l
    exact e (a.distinct (((r.node_iff _ _).mp (a.single d) _ n l).symm.trans
      ((r.node_iff _ _).mp (a.single i) _ n w)))
  rw [map_smul,z,smul_zero]

theorem spans : Submodule.span ℂ (Set.range a.basisTest) = fixedPart r := by
  apply Submodule.eq_of_le_of_finrank_le
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact Submodule.subset_span ⟨_,⟨_,rfl⟩,a.single i⟩
  rw [finrank_span_eq_card a.free,Fintype.card_fin,(a.hinge a.maximal).2.2.2]

end Five

end Rank41.Radial.Quint

#print axioms Rank41.Radial.Quint.Independent.five_groups
#print axioms Rank41.Radial.Quint.Five.spans
