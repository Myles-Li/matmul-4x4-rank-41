import ExtraLocal

/-! # Cancellation of both first-order correction terms -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter


theorem motion_row {l f : Extn.Form} {u : T} (one : l u = 1)
    (M : Mat4) (J : Operator) (low : Small J)
    (R H : T →ₗ[ℂ] V) (D : T → T → Mat4) (sym : ∀ x y, D x y = D y x)
    (e : ∀ x y : T, vecMulVec y.1 (R x) + f x • l y • M =
      D x y + (vecMulVec x.1 (H y) + l y • J x.1))
    {Q : Quad} (q : Extn.Sym Q) (fit : contract Q D = 0)
    (zero : l (Q l) = 0) (i : Fin 4) : H (Q (coord i)) = 0 := by
  let Y := R + H
  let F := J.comp head
  let value (x y : T) :=
    vecMulVec y.1 (Y x) + f x • l y • M + (0:ℂ) • (0:Mat4) + l x • F y
  have eq (x y : T) : value x y =
      D x y + (vecMulVec x.1 (H y) + l y • F x) + (vecMulVec y.1 (H x) + l x • F y) := by
    change vecMulVec y.1 (R x + H x) + _ + _ + _ =
      D x y + (vecMulVec x.1 (H y) + l y • J x.1) + _
    rw [← e,vecMulVec_add,zero_smul]
    abel
  have sw (x y) : value x y = value y x := by rw [eq,eq,sym x y]; abel
  let a : Angular := ⟨l,0,u,one,M,0,fun _ _ => rfl,Y,f,0,F,sw⟩
  obtain ⟨p,_,hp⟩ := low
  let j := LinearMap.inl ℂ V (ℂ × ℂ)
  obtain ⟨v,hv,kv,pv,nv⟩ := common_zero_three (l.comp j) (f.comp j) p
  have t := a.field (x := j v) (LinearMap.mem_ker.mpr (Prod.ext hv rfl))
  change vecMulVec v (Y u) + J v = f (j v) • M + (0:ℂ) • (0:Mat4) at t
  rw [hp,pv,show f (j v) = 0 from kv,zero_smul,zero_smul,zero_smul,add_zero,add_zero,
    vecMulVec_eq_zero] at t
  have pz : Q a.p ∈ joint a.l a.p := by
    change Q 0 ∈ joint l 0
    rw [map_zero]; exact Submodule.zero_mem _
  rw [a.propagate q (LinearMap.mem_ker.mpr (Prod.ext zero rfl)) pz H D fit eq i,
    show a.R a.u = 0 from t.resolve_left nv,smul_zero]

end Rank41.Extra

#print axioms Rank41.Extra.motion_row
