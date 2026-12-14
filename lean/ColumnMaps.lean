import RankControl

/-! # Column restrictions and support kernels -/

noncomputable section
namespace Rank41
open Module Matrix Rank41.Incidence


def applyMat : M4 ℂ →ₗ[ℂ] V →ₗ[ℂ] V where
  toFun M := M.mulVecLin
  map_add' M N := by apply LinearMap.ext; exact fun x => add_mulVec M N x
  map_smul' c M := by apply LinearMap.ext; exact fun x => smul_mulVec c M x

@[simp] theorem applyMat_apply (M : M4 ℂ) (x : V) : applyMat M x = M *ᵥ x := rfl

def atCol (x : V) : M4 ℂ →ₗ[ℂ] V := (LinearMap.applyₗ x).comp applyMat

@[simp] theorem atCol_apply (x : V) (M : M4 ℂ) : atCol x M = M *ᵥ x := rfl

theorem applyMat_inj : Function.Injective applyMat := by
  intro M N h
  apply Matrix.mulVec_injective
  funext u
  exact LinearMap.congr_fun h u

theorem outer_apply (x y z : V) : vecMulVec x y *ᵥ z = (y ⬝ᵥ z) • x := by
  rw [vecMulVec_mulVec]
  funext i
  change x i * (y ⬝ᵥ z) = (y ⬝ᵥ z) * x i
  exact mul_comm _ _

def restrictY (y : V) : M4 ℂ →ₗ[ℂ] (perp y) →ₗ[ℂ] V :=
  ((perp y).subtype.lcomp ℂ V).comp applyMat

theorem recover_outer {y v : V} (yv : y ⬝ᵥ v = 1) {M : M4 ℂ} (z : restrictY y M = 0) :
    M = vecMulVec (M *ᵥ v) y := by
  apply Matrix.mulVec_injective
  funext u
  let t := u - (y ⬝ᵥ u) • v
  have ht : t ∈ perp y := by
    change y ⬝ᵥ t = 0
    unfold t
    rw [dotProduct_sub,dotProduct_smul,yv,smul_eq_mul,mul_one,sub_self]
  have eq : applyMat M t = 0 := LinearMap.congr_fun z ⟨t,ht⟩
  unfold t at eq
  rw [map_sub,map_smul,applyMat_apply,applyMat_apply,sub_eq_zero] at eq
  rw [outer_apply,eq]

theorem hitsY {y : V} {B : M4 ℂ} (hz : vecMul y B = 0) (v : V) :
    B *ᵥ v ∈ perp y := by
  change y ⬝ᵥ B *ᵥ v = 0
  rw [dotProduct_mulVec,hz,zero_dotProduct]

variable {ι : Type*} [Fintype ι]

def pack (F : Square ℂ ι) (B : M4 ℂ) : M4 ℂ →ₗ[ℂ] Word ℂ ι where
  toFun M := send F M B
  map_add' M N := send_add F M N B
  map_smul' c M := send_smul F c M B

abbrev unseen (F : Square ℂ ι) (B : M4 ℂ) := LinearMap.ker (pack F B)

theorem unseen_injective {F : Square ℂ ι} (h : Correct F) {y v : V}
    (yv : y ⬝ᵥ v = 1) (det : Detects F y) {B : M4 ℂ} (ne : B ≠ 0) :
    Function.Injective ((restrictY y).domRestrict (unseen F B)) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro M e
  have z : M.val = vecMulVec (M.val *ᵥ v) y := recover_outer yv e
  obtain ⟨C,hit,supp⟩ := det B ne
  have eq : send F M.val B = 0 := M.property
  have s : send F M.val C = 0 := by
    funext k
    have a := congrFun eq k
    simp only [send_apply,Pi.zero_apply,mul_eq_zero] at a ⊢
    exact a.imp_right (supp k)
  have g := recover _ h M.val C
  rw [s,map_zero,z,vecMulVec_mul,eq_comm,vecMulVec_eq_zero] at g
  exact Subtype.ext (z.trans (by rw [g.resolve_right hit,zero_vecMulVec]; rfl))

end Rank41

#print axioms Rank41.unseen_injective
