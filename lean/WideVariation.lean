import CrossScalar

/-! # Eliminating a transverse variation with a full pencil -/

noncomputable section
namespace Rank41.Motion
open Module Matrix Rank41.Incidence

open Filter


variable {Y : Type} [AddCommGroup Y] [Module ℂ Y]
    {f g : T →ₗ[ℂ] Y} {R : T →ₗ[ℂ] V}

def Vary (f g : T →ₗ[ℂ] Y) (R : T →ₗ[ℂ] V) :=
  ∀ p q u v, f p = g q → f u = g v → vecMulVec p.1 (R v) + vecMulVec v.1 (R p) =
      vecMulVec u.1 (R q) + vecMulVec q.1 (R u)

theorem single_variation {X : Type} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    {P Q : X →ₗ[ℂ] T} (h : DisjointPencil P Q) (d : 4 ≤ finrank ℂ X)
    (hr : 2 ≤ rk R) (ex : ∀ x y, vecMulVec (P x).1 (R (Q y)) + vecMulVec (Q y).1 (R (P x)) =
      vecMulVec (P y).1 (R (Q x)) + vecMulVec (Q x).1 (R (P y))) : False := by
  have a (i : Fin 4) (x y) : (R (Q y)) i • head (P x) + (R (P x)) i • head (Q y) =
      (R (Q x)) i • head (P y) + (R (P y)) i • head (Q x) := by
    funext j
    have q := congrArg (fun m : Mat4 => m j i) (ex x y)
    simp only [Matrix.add_apply,vecMulVec_apply] at q
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,head,LinearMap.fst_apply]
    simpa only [mul_comm] using q

  have k := R.finrank_range_add_finrank_ker
  rw [dimT] at k
  unfold rk at hr
  let p := fun i : Fin 4 => (LinearMap.proj i).comp (R.comp P)
  let q := fun i : Fin 4 => (LinearMap.proj i).comp (R.comp Q)
  apply pencil_not_small h (LinearMap.ker R) _ _ (by omega) (by omega)
  · rintro _ ⟨x,rfl⟩
    exact LinearMap.mem_ker.mpr (funext fun i => cross_scalar_zero h d (p i) (q i) (a i) x)
  · rintro _ ⟨x,rfl⟩
    exact LinearMap.mem_ker.mpr (funext fun i => cross_scalar_zero h.swap d (q i) (p i)
      (fun u v => (add_comm _ _).trans ((a i v u).trans (add_comm _ _))) x)

theorem wide_variation (h : Vary f g R) (hr : 2 ≤ rk R)
    (small : finrank ℂ (LinearMap.range f ⊔ LinearMap.range g : Submodule ℂ Y) ≤ 8)
    (hf : Function.Injective f) (hg : Function.Injective g)
    (ne : ∀ t : ℂ, Function.Injective (f - t • g)) : False := by
  let L := f.coprod (-g)
  let K := LinearMap.ker L
  have sub : LinearMap.range L ≤ LinearMap.range f ⊔ LinearMap.range g := by
    rintro _ ⟨⟨p,q⟩,rfl⟩
    exact Submodule.add_mem_sup ⟨p,rfl⟩ ⟨-q,map_neg _ _⟩
  have d : 4 ≤ finrank ℂ K := by
    have a := (Submodule.finrank_mono sub).trans small
    have t := L.finrank_range_add_finrank_ker
    rw [finrank_prod,dimT] at t
    unfold K
    omega
  let P := (LinearMap.fst ℂ T T).domRestrict K
  let Q := (LinearMap.snd ℂ T T).domRestrict K
  have eq (x : K) : f (P x) = g (Q x) :=
    sub_eq_zero.mp (by rw [sub_eq_add_neg]; exact x.property)
  have ip : Function.Injective P := by
    intro x y e
    exact Subtype.ext (Prod.ext e (hg ((eq x).symm.trans ((congrArg f e).trans (eq y)))))
  have iq : Function.Injective Q := by
    intro x y e
    exact Subtype.ext (Prod.ext (hf ((eq x).trans ((congrArg g e).trans (eq y).symm))) e)
  apply single_variation (P := P) (Q := Q) _ d hr (fun x y => h _ _ _ _ (eq x) (eq y))
  refine ⟨ip,iq,?_⟩
  intro x nx c e
  apply nx
  apply ip
  apply ne c
  have t := eq x
  rw [e,map_smul] at t
  rw [map_zero,map_zero]
  exact sub_eq_zero.mpr t

end Rank41.Motion

#print axioms Rank41.Motion.wide_variation
