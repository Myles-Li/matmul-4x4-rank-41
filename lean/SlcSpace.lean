import TwvWide
import SlcRadial

/-! # Linear tests for the physical evaluation of a word on a plane -/

noncomputable section
namespace Rank41.Slc
open Module Matrix Rank41.Incidence Motion Extn Radial Pencil Twv

variable {n : ℕ} (F : Square ℂ (Fin n)) (i j : Fin n)

def record : Mat4 →ₗ[ℂ] Words n where
  toFun := ev F i j
  map_add' := ev_add F i j
  map_smul' c M := ev_smul F i j M c

abbrev quotient := Words n ⧸ LinearMap.range (record F i j)
abbrev Data := Words n × quotient F i j × quotient F i j
abbrev project := (LinearMap.range (record F i j)).mkQ

def act (w : Words n) : Mat4 →ₗ[ℂ] Words n :=
  LinearMap.pi fun k => w k • F.left k

theorem act_eq (M : Mat4) (w : Words n) : act F w M = diag F M w :=
  funext fun _ => mul_comm _ _

def error (T : Data F i j) : Mat4 →ₗ[ℂ] quotient F i j :=
  (project F i j).comp (act F T.1) - (F.left i).smulRight T.2.1 - (F.left j).smulRight T.2.2

theorem error_eq (M : Mat4) (T : Data F i j) : error F i j T M =
    project F i j (diag F M T.1) - F.left i M • T.2.1 - F.left j M • T.2.2 := by
  simp only [error,LinearMap.sub_apply,LinearMap.comp_apply,act_eq,LinearMap.smulRight_apply]

def test (b a : V) : Data F i j →ₗ[ℂ] quotient F i j where
  toFun T := error F i j T (vecMulVec a b)
  map_add' u v := by
    simp only [error_eq,Prod.fst_add,Prod.snd_add,map_add,smul_add]
    abel
  map_smul' t u := by
    simp only [error_eq,Prod.smul_fst,Prod.smul_snd,map_smul,RingHom.id_apply,smul_sub]
    rw [smul_comm t,smul_comm t]

def sections : Submodule ℂ (V →ₗ[ℂ] Data F i j) where
  carrier := {σ | ∀ b, active i j (σ b).1 ∧ ∀ a, test F i j b a (σ b) = 0}
  zero_mem' := by simp [active]
  add_mem' := by
    rintro σ τ p q b
    have x := p b
    have y := q b
    constructor
    · simp [active,x.1.1,x.1.2,y.1.1,y.1.2]
    intro a
    rw [LinearMap.add_apply,map_add,x.2,y.2,zero_add]
  smul_mem' := by
    rintro s σ p b
    have x := p b
    constructor
    · simp [active,x.1.1,x.1.2]
    intro a
    rw [LinearMap.smul_apply,map_smul,x.2,smul_zero]

def Generic (y : V) := ∀ i j, Peak (sections F i j) y

theorem selectable : Selectable (Generic F) :=
  all_selectable (fun i y => ∀ j, Peak (sections F i j) y)
    (fun i => all_selectable (fun j => Peak (sections F i j)) (fun _ => peak_selectable _))

abbrev sectionAt (b : V) := restrictAt (sections F i j) b

variable {F i j}

theorem section_test (σ : sections F i j) (a b : V) : test F i j b a (σ.val b) = 0 :=
  (σ.property b).2 a

theorem switch (σ : sections F i j) (a b c : V) :
    test F i j b a (σ.val c) + test F i j c a (σ.val b) = 0 := by
  have m := section_test σ a (b+c)
  have l (u : Data F i j) : test F i j (b+c) a u = test F i j b a u + test F i j c a u := by
    change error F i j u _ = _ + _
    rw [vecMulVec_add,map_add]
    rfl
  rw [map_add,map_add,l,l,section_test,section_test,zero_add,add_zero,add_comm] at m
  exact m

theorem switch_zero (σ : sections F i j) {y : V} (e : σ.val y = 0) (b a : V) :
    test F i j y a (σ.val b) = 0 := by
  have h := switch σ a y b
  rwa [e,map_zero,add_zero] at h

theorem move_section {y : V} (hy : Generic F y) (σ : sections F i j)
    (e : σ.val y = 0) :
    ∃ T : V →ₗ[ℂ] sections F i j, ∀ b, (T b).val y = σ.val b := by
  let S := sections F i j
  let : AddCommGroup S := Module.addCommMonoidToAddCommGroup ℂ
  let A := restrictAt S
  have q (b : V) : σ.val b ∈ LinearMap.range (A y) := by
    apply vary_kernel (A y) (A b) _ (x := σ) e
    apply Filter.Eventually.of_forall
    intro t
    rw [← map_smul,← map_sub]
    have h := hy i j (b-t • y)
    rwa [atPoint_eq,atPoint_eq] at h
  obtain ⟨G,g⟩ := choose_section (X := S) (Y := Data F i j) (A y)
  exact ⟨G.comp σ.val,fun b => g _ (q b)⟩

end Rank41.Slc

#print axioms Rank41.Slc.selectable
#print axioms Rank41.Slc.move_section
