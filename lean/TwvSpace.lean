import TwvLaws

/-! # Simultaneous tensors and evaluation -/

noncomputable section
namespace Rank41.Twv
open Module Matrix Rank41.Incidence Rank41.Radial
variable {n : ℕ} {F : Square ℂ (Fin n)} {i j : Fin n}


theorem Carries.add {T U : Tensor n} {v w : Words n}
    (a : Carries F i j T v) (b : Carries F i j U w) : Carries F i j (T+U) (v+w) := by
  intro M h
  rw [map_add,a _ h,b _ h,block_add,ev_add]
  simp only [stack,LinearMap.add_apply,Prod.fst_add,Finset.sum_add_distrib]
  abel

theorem Carries.smul {T : Tensor n} {v : Words n}
    (a : Carries F i j T v) (l : ℂ) : Carries F i j (l • T) (l • v) := by
  intro M h
  rw [map_smul,a _ h,block_smul,ev_smul,smul_add]
  simp only [stack,LinearMap.smul_apply,Prod.smul_fst,Finset.smul_sum]

def system (F : Square ℂ (Fin n)) (i j : Fin n) : Submodule ℂ (Tensor n) where
  carrier := Compatible F i j
  zero_mem' := by
    refine ⟨fun c => legal_zero,fun _ _ _ _ => rfl,0,?_⟩
    intro M h
    have z : blocks F M 0 = 0 := by ext; simp [blocks,decodeRow]
    rw [z]
    simp [stack]
    funext k
    simp [ev]

  add_mem' := by
    rintro T U ⟨a,c,v,f⟩ ⟨b,d,w,g⟩
    refine ⟨fun x => (a x).add (b x),?_,v+w,f.add g⟩
    intro x y z s
    simp only [LinearMap.add_apply,Prod.snd_add,c x y z s,d x y z s]
  smul_mem' := by
    rintro l T ⟨a,c,v,f⟩
    refine ⟨fun x => (a x).smul l,?_,l • v,f.smul l⟩
    intro x y z s
    simp only [LinearMap.smul_apply,Prod.smul_snd,c x y z s]

theorem system_iff {T : Tensor n} : T ∈ system F i j ↔ Compatible F i j T := Iff.rfl

def evalSystem (F : Square ℂ (Fin n)) (i j : Fin n) :
    V →ₗ[ℂ] (system F i j) →ₗ[ℂ] Datum n where
  toFun y := (LinearMap.applyₗ y).domRestrict _
  map_add' a b := LinearMap.ext fun T => map_add T.val a b
  map_smul' c a := LinearMap.ext fun T => map_smul T.val c a

theorem evalSystem_eq (y : V) (T : system F i j) : evalSystem F i j y T = T.val y := rfl

end Rank41.Twv

#print axioms Rank41.Twv.system
#print axioms Rank41.Twv.evalSystem
