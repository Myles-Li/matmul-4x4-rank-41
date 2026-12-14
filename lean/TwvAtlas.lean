import TwvBandLift

/-! # The lifted four-parameter pencil in coordinates -/

noncomputable section
namespace Rank41.Twv
open Module Matrix Rank41.Incidence Rank41.Radial
variable {n : ℕ} {r : Radial n}


structure Atlas (r : Radial n) extends Band r where
  P : V ≃ₗ[ℂ] Two × Two
  B : Two →ₗ[ℂ] V →ₗ[ℂ] Two
  link : ∀ x, B x r.y = x ∧ B x b = 0 ∧
    Compatible r.F r.i r.j (toBand.row.comp (B x))

namespace Atlas
variable (a : Atlas r)

def tensor : V →ₗ[ℂ] V →ₗ[ℂ] Two :=
  (a.toBand.action.flip.coprod a.B).comp a.P.toLinearMap

theorem tensor_eq (v c : V) :
    a.tensor v c = a.toBand.action c (a.P v).1 + a.B (a.P v).2 c := rfl

theorem tensor_y (v : V) : a.tensor v r.y = (a.P v).2 := by
  rw [a.tensor_eq,a.toBand.action_y,(a.link _).1,zero_add]

theorem tensor_b (v : V) : a.tensor v a.b = (a.P v).1 := by
  rw [a.tensor_eq,a.toBand.action_b,(a.link _).2.1,add_zero]

theorem tensor_ok (v : V) :
    Compatible r.F r.i r.j (a.toBand.row.comp (a.tensor v)) := by
  have e : a.toBand.row.comp (a.tensor v) =
      a.toBand.row.comp (a.toBand.action.flip (a.P v).1) + a.toBand.row.comp (a.B (a.P v).2) := by
    apply LinearMap.ext
    intro c
    rw [LinearMap.comp_apply,a.tensor_eq,map_add]
    rfl
  rw [e]
  exact (system r.F r.i r.j).add_mem (a.toBand.action_ok _) (a.link _).2.2

def seed : Two →ₗ[ℂ] V := a.P.symm.toLinearMap.comp (LinearMap.inl ℂ Two Two)

theorem projection (x : Two) : a.P (a.seed x) = (x,0) := a.P.apply_symm_apply _

theorem seed_eq (x : Two) (c : V) : a.tensor (a.seed x) c = a.toBand.action c x := by
  rw [a.tensor_eq,a.projection]
  simp

def column (f : Two →ₗ[ℂ] ℂ) : V →ₗ[ℂ] V :=
  LinearMap.pi fun k : Fin 4 => f.comp (a.tensor.flip (Pi.single k 1))

theorem column_eq (f : Two →ₗ[ℂ] ℂ) (c v : V) :
    c ⬝ᵥ a.column f v = f (a.tensor v c) := by
  change ∑ i : Fin 4, c i * f (a.tensor v (Pi.single i 1)) = _
  conv_rhs => rw [← coord_sum c,map_sum,map_sum]
  simp only [map_smul,smul_eq_mul]

def C := LinearMap.toMatrix' (a.column (LinearMap.fst ℂ ℂ ℂ))
def D := LinearMap.toMatrix' (a.column (LinearMap.snd ℂ ℂ ℂ))

theorem coord (v c : V) :
    a.tensor v c = (c ⬝ᵥ (a.C *ᵥ v),c ⬝ᵥ (a.D *ᵥ v)) := by
  rw [C,D,LinearMap.toMatrix'_mulVec,LinearMap.toMatrix'_mulVec,
    a.column_eq,a.column_eq]
  rfl

theorem sep (v : V) (x : a.C *ᵥ v = 0) (y : a.D *ᵥ v = 0) : v = 0 := by
  have z (c) : a.tensor v c = 0 := by
    rw [a.coord,x,y,dotProduct_zero]
    rfl
  apply a.P.injective
  rw [map_zero]
  exact Prod.ext (a.tensor_b v ▸ z a.b) (a.tensor_y v ▸ z r.y)

end Atlas

end Rank41.Twv

#print axioms Rank41.Twv.Atlas.tensor_ok
#print axioms Rank41.Twv.Atlas.coord
#print axioms Rank41.Twv.Atlas.sep
