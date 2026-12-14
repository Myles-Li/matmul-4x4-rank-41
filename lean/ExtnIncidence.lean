import ExtnInfinite

/-! # An affine system for the two radial input restrictions -/

noncomputable section
namespace Rank41.Extn
open Module Matrix Rank41.Incidence

open Radial Motion Pencil Filter Topology
variable {n : ℕ} {r : Radial n} {b : V}


open scoped Matrix.Norms.Elementwise

abbrev RadIndex (n : ℕ) := Fin n × Fin n × Finset (Fin n)
abbrev Grid (n : ℕ) := Words n × Words n × Words n × (Fin 4 → Mat4)
abbrev Check (n : ℕ) := Words n × (Fin 4 → Words n) × (Fin 4 → V) × (Fin 4 → V)

variable (F : Square ℂ (Fin n)) (j : RadIndex n)

def coordinate (s : Fin 4) : V := Pi.single s 1

def static : Grid n →ₗ[ℂ] Check n where
  toFun z := (fun i => if i ∈ j.2.2 then z.1 i else 0,
    (fun s i => if i ∈ j.2.2 then 0 else -F.right i (z.2.2.2 s)),0,0)
  map_add' z w := by
    ext <;> simp <;> split <;> (try simp_all)
    abel
  map_smul' c z := by
    ext <;> simp

def varying (y : V) : Grid n →ₗ[ℂ] Check n where
  toFun z := (0,(fun s i => if i ∈ j.2.2 then 0 else
    F.left i (vecMulVec (coordinate s) y) * z.1 i -
    F.left j.1 (vecMulVec (coordinate s) y) * z.2.1 i -
    F.left j.2.1 (vecMulVec (coordinate s) y) * z.2.2.1 i),
    fun s => vecMul y (z.2.2.2 s),0)
  map_add' z w := by
    apply Prod.ext (by simp)
    apply Prod.ext
    · funext s i
      simp only [Prod.snd_add,Pi.add_apply,Prod.fst_add]
      split <;> ring
    exact Prod.ext (funext fun s => Matrix.vecMul_add (z.2.2.2 s) (w.2.2.2 s) y) (by simp)
  map_smul' c z := by
    apply Prod.ext (by simp)
    apply Prod.ext
    · funext s i
      simp only [Prod.smul_snd,Pi.smul_apply,Prod.smul_fst,RingHom.id_apply,smul_eq_mul]
      split <;> ring
    exact Prod.ext (funext fun s => Matrix.vecMul_smul y c (z.2.2.2 s)) (by simp)

def weighted : V →ₗ[ℂ] Grid n →ₗ[ℂ] Check n where
  toFun := varying F j
  map_add' y v := by
    apply LinearMap.ext
    intro z
    apply Prod.ext (by simp [varying])
    apply Prod.ext
    · funext s i
      simp [varying,vecMulVec_add]
      split <;> ring
    exact Prod.ext (funext fun s => Matrix.add_vecMul (z.2.2.2 s) y v) (by simp [varying])
  map_smul' c y := by
    apply LinearMap.ext
    intro z
    apply Prod.ext (by simp [varying])
    apply Prod.ext
    · funext s i
      simp [varying,vecMulVec_smul]
      split <;> ring
    exact Prod.ext (funext fun s => Matrix.smul_vecMul c y (z.2.2.2 s)) (by simp [varying])

def lastCheck : V →ₗ[ℂ] Grid n →ₗ[ℂ] Check n where
  toFun b := {
    toFun z := (0,0,0,fun s => vecMul b (z.2.2.2 s))
    map_add' x y := by simp [vecMul_add];rfl
    map_smul' c x := by simp [vecMul_smul];rfl }
  map_add' x y := by apply LinearMap.ext; intro z; simp [add_vecMul];rfl
  map_smul' c x := by apply LinearMap.ext; intro z; simp [smul_vecMul];rfl

def rankChoice := PairPeak (static F) (weighted F) (fun _ => lastCheck)

theorem select_rank : Selectable (rankChoice F) :=
  pair_peak _ _ _

end Rank41.Extn

#print axioms Rank41.Extn.select_rank
