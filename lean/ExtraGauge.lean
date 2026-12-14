import ExtraShear

/-! # A linear test for relations without two moving factors -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter

open Poles
variable {r : Radial 40} {s : Split r} {b : V} {B : r.pairSpace} {J : Finset (Fin 40)}


open Minor
namespace Turn

variable {F : Square ℂ (Fin 40)} {k : Key} {y : V} {Q : Tensor}

abbrev Aux (k : Key) := Tensor × (↥k.2.2 → U)
abbrev Targets (k : Key) := U × U × (↥k.2.2 → U) × (↥k.2.2 → ℂ)

def domain (k : Key) : Submodule ℂ (Aux k) where
  carrier := {z | Balanced z.1 ∧ Light z.1}
  zero_mem' := ⟨fun l m => by simp,fun l => rfl⟩
  add_mem' {x y} h p := by
    refine ⟨fun l m => ?_,fun l => ?_⟩
    · simp only [Prod.fst_add,LinearMap.add_apply,map_add,h.1 l m,p.1 l m]
    simp only [Prod.fst_add,LinearMap.add_apply,Prod.snd_add,h.2 l,p.2 l,add_zero]
  smul_mem' t x h := by
    refine ⟨fun l m => ?_,fun l => ?_⟩
    · simp only [Prod.smul_fst,LinearMap.smul_apply,map_smul,h.1 l m]
    simp only [Prod.smul_fst,LinearMap.smul_apply,Prod.smul_snd,h.2 l,smul_zero]

def weigh (k : Key) (a : Fin 40 → D) : Aux k →ₗ[ℂ] Targets k where
  toFun z := (z.1 (a k.1),z.1 (a k.2.1),fun i => z.1 (a i),fun i => a i (z.2 i))
  map_add' x z := by
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (funext fun i => ?_)))
    exact (a i).map_add (x.2 i) (z.2 i)
  map_smul' t x := by
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (funext fun i => ?_)))
    exact (a i).map_smul t (x.2 i)

def action (k : Key) : (Fin 40 → D) →ₗ[ℂ] (domain k →ₗ[ℂ] Targets k) where
  toFun a := (weigh k a).domRestrict (domain k)
  map_add' a c := by
    apply LinearMap.ext
    intro z
    exact Prod.ext (z.val.1.map_add _ _) (Prod.ext (z.val.1.map_add _ _)
      (Prod.ext (funext fun i => z.val.1.map_add (a i) (c i)) rfl))
  map_smul' t a := by
    apply LinearMap.ext
    intro z
    exact Prod.ext (z.val.1.map_smul t _) (Prod.ext (z.val.1.map_smul t _)
      (Prod.ext (funext fun i => z.val.1.map_smul t (a i)) rfl))

def fixed (k : Key) : domain k →ₗ[ℂ] Targets k where
  toFun z := (0,0,-z.val.2,0)
  map_add' x z := by simp [add_comm]
  map_smul' t x := by simp

def test (F : Square ℂ (Fin 40)) (k : Key) (y b : V) :=
  fixed k + action k (fun i => dual y b (F.left i))

theorem test_iff {z : domain k} :
    test F k y b z = 0 ↔
      Sol F k y b z.val.1 ∧ ∀ i : ↥k.2.2, z.val.2 i = z.val.1 (dual y b (F.left i)) := by
  let a := fun i => dual y b (F.left i)
  change (0,0,-z.val.2,0) +
    (z.val.1 (a k.1),z.val.1 (a k.2.1),fun i : ↥k.2.2 => z.val.1 (a i),
      fun i : ↥k.2.2 => a i (z.val.2 i)) = (0,0,0,0) ↔ _
  simp only [Prod.mk_add_mk,zero_add,Prod.mk.injEq,neg_add_eq_zero,funext_iff,Pi.zero_apply]
  constructor
  · rintro ⟨l,d,e,n⟩
    refine ⟨⟨z.property.1,l,d,fun i h => ?_⟩,e⟩
    have u := n ⟨i,h⟩
    rw [e] at u
    exact u
  rintro ⟨h,e⟩
  refine ⟨h.left,h.right,e,fun i => ?_⟩
  rw [e]
  exact h.outside _ i.property

end Turn

end Rank41.Extra

#print axioms Rank41.Extra.Turn.test_iff
