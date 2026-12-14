import ExtraGauge

/-! # Rank comparison for the linear test -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter

open Poles
variable {r : Radial 40} {s : Split r} {b : V} {B : r.pairSpace} {J : Finset (Fin 40)}


open Minor
namespace Turn

variable {F : Square ℂ (Fin 40)} {k : Key} {y : V} {Q : Tensor}

theorem live_iff :
    Has F k y b ↔ LinearMap.ker (test F k y b) ≠ ⊥ := by
  constructor
  · rintro ⟨Q,n,h,l⟩ bad
    let z : domain k := ⟨(Q,fun i => Q (dual y b (F.left i))),h.sym,l⟩
    have m : z ∈ LinearMap.ker (test F k y b) :=
      LinearMap.mem_ker.mpr (test_iff.mpr ⟨h,fun _ => rfl⟩)
    rw [bad,Submodule.mem_bot] at m
    exact n (congrArg (fun z : domain k => z.val.1) m)
  intro a
  obtain ⟨z,u,n⟩ := Submodule.exists_mem_ne_zero_of_ne_bot a
  obtain ⟨h,d⟩ := test_iff.mp (LinearMap.mem_ker.mp u)
  refine ⟨z.val.1,fun e => n ?_,h,z.property.2⟩
  exact Subtype.ext (Prod.ext e (funext fun i => by rw [d,e]; rfl))

def address (F : Square ℂ (Fin 40)) : (V × V) →ₗ[ℂ] Fin 40 → D where
  toFun z i := dual z.1 z.2 (F.left i)
  map_add' x z := by
    funext i
    apply LinearMap.ext
    intro u
    simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,LinearMap.add_apply,
      dual_at,vecMulVec_add,map_add]
    abel
  map_smul' c z := by
    funext i
    apply LinearMap.ext
    intro u
    simp only [Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,LinearMap.smul_apply,
      dual_at,vecMulVec_smul,map_smul,RingHom.id_apply,smul_add]

def first (F : Square ℂ (Fin 40)) (k : Key) :=
  ((action k).comp (address F)).comp (LinearMap.inl ℂ V V)

def last (F : Square ℂ (Fin 40)) (k : Key) :=
  ((action k).comp (address F)).comp (LinearMap.inr ℂ V V)

theorem separate (F : Square ℂ (Fin 40)) (k : Key) (y b : V) :
    test F k y b = fixed k + first F k y + last F k b := by
  change fixed k + action k (address F (y,b)) =
    fixed k + action k (address F (y,0)) + action k (address F (0,b))
  rw [add_assoc,← map_add,← map_add,Prod.mk_add_mk,add_zero,zero_add]

local instance (k : Key) : AddCommGroup (domain k) :=
  Module.addCommMonoidToAddCommGroup ℂ

theorem promote {z w : V} (h : rk (test F k z w) ≤ rk (test F k y b)) :
    Has F k y b → Has F k z w := by
  rw [live_iff,live_iff]
  have m := (test F k y b).finrank_range_add_finrank_ker
  have n := (test F k z w).finrank_range_add_finrank_ker
  intro l j
  apply l
  apply Submodule.finrank_eq_zero.mp
  rw [j,finrank_bot] at n
  unfold rk at h
  omega

end Turn

end Rank41.Extra

#print axioms Rank41.Extra.Turn.promote
#print axioms Rank41.Extra.Turn.separate
