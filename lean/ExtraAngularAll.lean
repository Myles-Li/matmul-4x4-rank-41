import ExtraSlopes

/-! # A contraction with nonzero quadratic cost -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter

theorem motion_general {l f : Extn.Form} {u : T} (one : l u = 1)
    (M : Mat4) (J : Operator) (low : Small J)
    (R H : T →ₗ[ℂ] V) (D : T → T → Mat4) (sym : ∀ x y, D x y = D y x)
    (e : ∀ x y : T, vecMulVec y.1 (R x) + f x • l y • M =
      D x y + (vecMulVec x.1 (H y) + l y • J x.1))
    {Q : Quad} (q : Extn.Sym Q) (fit : contract Q D + J (Q l).1 = f (Q l) • M) (i : Fin 4) : H (Q (coord i)) = 0 := by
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
  have z (x : T) : R x = -H x := by
    apply eq_neg_of_add_eq_zero_left
    change a.R x = 0
    rw [a.row,show a.R a.u = 0 from t.resolve_left nv,smul_zero]
  have ctr := contract_congr (Q := Q) e
  have v : contract Q (fun x y => f x • l y • M) = f (Q l) • M := by
    apply Eq.trans _ (contract_right q l (f.smulRight M))
    exact contract_congr fun _ _ => smul_comm _ _ _
  have jj : contract Q (fun x y => l y • J x.1) = J (Q l).1 := contract_right q l (J.comp head)
  rw [contract_add,v,contract_add,contract_add,jj] at ctr
  rw [← fit,add_left_comm (contract Q D),add_right_cancel_iff] at ctr
  funext j
  have a := congrArg (fun M : Mat4 => M i j) ctr
  rw [contract_rows' q,contract_rows,z,Pi.neg_apply] at a
  change H (Q (coord i)) j = 0
  linear_combination -a / 2

end Rank41.Extra

#print axioms Rank41.Extra.motion_general
