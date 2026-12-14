import RowAction

/-! # Evaluating the output errors on a spectral line or a length-two chain -/

noncomputable section
namespace Rank41.Radial
open Module Matrix Rank41.Incidence
variable {n : ℕ} (r : Radial n)


open Pencil

theorem edge_rank {X : Type} [AddCommGroup X] [Module ℂ X] (L : r.J →ₗ[ℂ] X) :
    rk L + finrank ℂ r.E ≤ finrank ℂ r.J + rk (L.comp r.edges) := by
  have inj : Function.Injective r.edges := fun _ _ e => r.edge_inj (congrArg Subtype.val e)
  let D := LinearMap.ker (L.comp r.edges)
  have t : LinearMap.range (r.edges.domRestrict D) ≤ LinearMap.ker L := by
    rintro _ ⟨x,rfl⟩
    exact x.property
  have d := Submodule.finrank_mono t
  rw [LinearMap.finrank_range_of_inj (f := r.edges.domRestrict D)
    (fun _ _ e => Subtype.ext (inj e))] at d
  have a := (L.comp r.edges).finrank_range_add_finrank_ker
  have b := L.finrank_range_add_finrank_ker
  unfold D at d
  unfold rk
  omega

abbrev onTest (z : V) := (atCol z).domRestrict r.J
abbrev onRow (z : V) := (dotLeft z).comp ((LinearMap.fst ℂ V V).domRestrict r.E)

variable {K : End ℂ V} {z v : V} {c : ℂ}

theorem test_edge (k : r.RowAction K) (u : r.E) (a : V) :
    r.onTest a (r.edges u) = (r.onRow a u) • r.p - (r.onRow (K a) u) • r.x := by
  change (vecMulVec r.p u.val.1 - vecMulVec r.x u.val.2) *ᵥ a =
    (a ⬝ᵥ u.val.1) • r.p - ((K a) ⬝ᵥ u.val.1) • r.x
  rw [sub_mulVec,outer_apply,outer_apply,k _ _ u.property,dotProduct_comm u.val.1 a,
    dotProduct_comm u.val.1 (K a)]

theorem root_test (k : r.RowAction K) (a : K z = c • z) (u : r.E) :
    r.onTest z (r.edges u) = r.onRow z u • r.theta c := by
  rw [r.test_edge k,a]
  change (z ⬝ᵥ u.val.1) • r.p - ((c • z) ⬝ᵥ u.val.1) • r.x =
    (z ⬝ᵥ u.val.1) • (r.p - c • r.x)
  rw [smul_dotProduct,smul_eq_mul,smul_sub,smul_smul,mul_comm c]

theorem root_limit (k : r.RowAction K) (a : K z = c • z) :
    rk (r.onTest z) + finrank ℂ r.E ≤ finrank ℂ r.J + 1 := by
  have sub : LinearMap.range ((r.onTest z).comp r.edges) ≤ ray (r.theta c) := by
    rintro _ ⟨u,rfl⟩
    exact Submodule.mem_span_singleton.mpr ⟨_,(r.root_test k a u).symm⟩
  exact (r.edge_rank _).trans (Nat.add_le_add le_rfl
    ((Submodule.finrank_mono sub).trans (dim_ray _)))

theorem chain_limit (k : r.RowAction K) (a : K z = c • z)
    (e : K v - c • v = z) :
    rk ((r.onTest z).prod (r.onTest v)) + finrank ℂ r.E ≤ finrank ℂ r.J + 2 := by
  let L := (r.onTest z).prod (r.onTest v)
  let A := (r.onRow z).prod (r.onRow v)
  have m : rk (L.comp r.edges) ≤ rk A := by
    apply rk_mono
    intro u h
    have f : z ⬝ᵥ u.val.1 = 0 := congrArg Prod.fst h
    have g : v ⬝ᵥ u.val.1 = 0 := congrArg Prod.snd h
    apply Prod.ext
    · change r.onTest z (r.edges u) = 0
      rw [r.root_test k a,show r.onRow z u = 0 from f,zero_smul]
    change r.onTest v (r.edges u) = 0
    rw [r.test_edge k,sub_eq_iff_eq_add.mp e]
    change (v ⬝ᵥ u.val.1) • r.p - ((z + c • v) ⬝ᵥ u.val.1) • r.x = 0
    rw [g,add_dotProduct,smul_dotProduct,f,g,smul_zero,add_zero,zero_smul,zero_smul,sub_zero]
  have t := Submodule.finrank_le (LinearMap.range A)
  rw [finrank_prod,finrank_self] at t
  exact (r.edge_rank L).trans (Nat.add_le_add le_rfl (m.trans t))

end Rank41.Radial

#print axioms Rank41.Radial.chain_limit
