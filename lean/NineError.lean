import NinePrices

/-! # Testing an active label on a partial row action -/

noncomputable section
namespace Rank41.Nine
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv
open CoefficientRankSum RectangularCompletion

variable {r s : Radial 40} {t : Twv.Frame r}

namespace Eight
variable {K : End ℂ V}


variable {z v : V} {c : ℂ}

theorem Data.error (g : Data r) (k : Partial r K)
    {i : Fin 40} (hi : i ∉ r.I) :
    ∃ M ∈ r.J, ∀ z ∈ ann r.W, M *ᵥ z = r.ratio i • (r.F.output i *ᵥ z) - r.F.output i *ᵥ (K z) := by
  let P := fun U W : Mat4 => ∃ M ∈ r.J, ∀ z ∈ ann r.W, M *ᵥ z = W *ᵥ z - U *ᵥ (K z)
  have a : P (out r.F (Pi.single i 1)) (r.decode r.P (Pi.single i 1)) := by
    apply r.lift_full g.chosen.strong.cov g.full P _ _ _ _ (r.off_single hi)
    · rintro A B C D ⟨M,m,e⟩ ⟨N,n,f⟩
      refine ⟨_,r.J.add_mem m n,fun z l => ?_⟩
      rw [add_mulVec,e _ l,f _ l,add_mulVec,add_mulVec,add_sub_add_comm]
    · intro a u v p
      refine ⟨0,r.J.zero_mem,fun z l => ?_⟩
      rw [zero_mulVec,outer_apply,outer_apply,k u v p z l,sub_self]
    · intro M m
      exact ⟨M,m,fun z l => by rw [zero_mulVec,sub_zero]⟩
  rw [(r.on_single i).1,(r.on_single i).2] at a
  obtain ⟨M,m,e⟩ := a
  exact ⟨M,m,fun z l => by rw [e _ l,smul_mulVec]⟩


theorem edge_value (k : Partial r K) (hz : z ∈ ann r.W) (u : r.E) :
    r.onTest z (r.edges u) = (r.onRow z u) • r.p - (r.onRow (K z) u) • r.x := by
  change (vecMulVec r.p u.val.1 - vecMulVec r.x u.val.2) *ᵥ z =
    (z ⬝ᵥ u.val.1) • r.p - ((K z) ⬝ᵥ u.val.1) • r.x
  rw [sub_mulVec,outer_apply,outer_apply,k _ _ u.property z hz,dotProduct_comm u.val.1 z,
    dotProduct_comm u.val.1 (K z)]

theorem edge_root (k : Partial r K) (hz : z ∈ ann r.W) (a : K z = c • z) (u : r.E) :
    r.onTest z (r.edges u) = r.onRow z u • r.theta c := by
  rw [edge_value k hz,a]
  change (z ⬝ᵥ u.val.1) • r.p - ((c • z) ⬝ᵥ u.val.1) • r.x =
    (z ⬝ᵥ u.val.1) • (r.p - c • r.x)
  rw [smul_dotProduct,smul_eq_mul,smul_sub,smul_smul,mul_comm c]

theorem Data.chain_cost (g : Data r) (k : Partial r K) (hz : z ∈ ann r.W)
    (hv : v ∈ ann r.W) (a : K z = c • z) (e : K v - c • v = z) :
    rk ((r.onTest z).prod (r.onTest v)) ≤ 3 := by
  let L := (r.onTest z).prod (r.onTest v)
  let A := (r.onRow z).prod (r.onRow v)
  have m : rk (L.comp r.edges) ≤ rk A := by
    apply rk_mono
    intro u h
    have f : z ⬝ᵥ u.val.1 = 0 := congrArg Prod.fst h
    have g : v ⬝ᵥ u.val.1 = 0 := congrArg Prod.snd h
    apply Prod.ext
    · change r.onTest z (r.edges u) = 0
      rw [edge_root k hz a,show r.onRow z u = 0 from f,zero_smul]
    change r.onTest v (r.edges u) = 0
    rw [edge_value k hv,sub_eq_iff_eq_add.mp e]
    change (v ⬝ᵥ u.val.1) • r.p - ((z + c • v) ⬝ᵥ u.val.1) • r.x = 0
    rw [g,add_dotProduct,smul_dotProduct,f,g,smul_zero,add_zero,zero_smul,zero_smul,sub_zero]
  have t := Submodule.finrank_le (LinearMap.range A)
  rw [finrank_prod,finrank_self] at t
  apply le_trans _ (Nat.add_le_add_left (m.trans t) 1)
  apply g.cost
  intro x y h u w
  have f (d : V) (hd : d ∈ ann r.W) :
      (vecMulVec r.d x + vecMulVec r.e y) *ᵥ d = 0 := by
    rw [add_mulVec,outer_apply,outer_apply,dotProduct_comm x,dotProduct_comm y,
      ann_iff.mp hd _ u,ann_iff.mp hd _ w,zero_smul,zero_smul,add_zero]
  exact Prod.ext (f _ hz) (f _ hv)

end Eight
end Rank41.Nine

#print axioms Rank41.Nine.Eight.Data.error
#print axioms Rank41.Nine.Eight.Data.chain_cost
