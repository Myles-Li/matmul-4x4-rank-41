import ExtraPairRank

/-! # The two-normal linear system with an output constraint on a fixed set -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter

open Poles
variable {r : Radial 40} {s : Split r} {b : V} {B : r.pairSpace} {J : Finset (Fin 40)}


open Minor

abbrev Index := Fin 40 × Fin 40 × Finset (Fin 40) × Finset (Fin 40)

def place (r : Radial 40) (G L : Finset (Fin 40)) : Index := (r.i,r.j,G,L)

def portion (J : Finset (Fin 40)) : Words 40 →ₗ[ℂ] Words 40 :=
  LinearMap.pi fun i => if i ∈ J then LinearMap.proj i else 0

theorem portion_in {i : Fin 40} (hi : i ∈ J) (w : Words 40) : portion J w i = w i := by
  simp [portion,hi]

theorem portion_out {i : Fin 40} (hi : i ∉ J) (w : Words 40) : portion J w i = 0 := by
  simp [portion,hi]

def effect (F : Square ℂ (Fin 40)) (G : Finset (Fin 40)) (M : Mat4) :=
  (out F).comp ((portion G).comp (send F M))

def allowed (F : Square ℂ (Fin 40)) (k : Index) : Submodule ℂ Mat4 :=
  ⨅ (w : Words 40) (_ : w ≠ 0) (_ : out F w = 0) (_ : w ∈ supportedOff k.2.2.1ᶜ)
    (M : Mat4) (_ : F.left k.1 M = 0) (_ : F.left k.2.1 M = 0),
    (Extn.line (out F (portion k.2.2.2 w))).comap (effect F k.2.2.1 M)

theorem allowed_iff {F : Square ℂ (Fin 40)} {a : Index} {N : Mat4} :
    N ∈ allowed F a ↔
    ∀ w : Words 40, w ≠ 0 → out F w = 0 → w ∈ supportedOff a.2.2.1ᶜ →
      ∀ M : Mat4, F.left a.1 M = 0 → F.left a.2.1 M = 0 →
        effect F a.2.2.1 M N ∈ Extn.line (out F (portion a.2.2.2 w)) := by
  simp only [allowed,Submodule.mem_iInf,Submodule.mem_comap]

abbrev Record := (Mat4 →ₗ[ℂ] Mat4) × Words 40 × Words 40 × Words 40

def restricted (F : Square ℂ (Fin 40)) (k : Index) : Submodule ℂ Record where
  carrier := {z | ∀ M, z.1 M ∈ allowed F k}
  zero_mem' M := (allowed F k).zero_mem
  add_mem' ha hb M := (allowed F k).add_mem (ha M) (hb M)
  smul_mem' t x h M := (allowed F k).smul_mem t (h M)

def sideTerms (F : Square ℂ (Fin 40)) (k : Index) (i : Fin 40) (x : Record) :
    Mat4 →ₗ[ℂ] ℂ := (F.right i).comp x.1 -
      (x.2.1 i • F.left i + x.2.2.1 i • F.left k.1 + x.2.2.2 i • F.left k.2.1)

abbrev outside (k : Index) := {i : Fin 40 // i ≠ k.1 ∧ i ≠ k.2.1 ∧ i ∉ k.2.2.1}

def compareMap (F : Square ℂ (Fin 40)) (k : Index) (i : Fin 40) :
    Record →ₗ[ℂ] Mat4 →ₗ[ℂ] ℂ where
  toFun := sideTerms F k i
  map_add' x y := by
    apply LinearMap.ext
    intro M
    simp only [sideTerms,LinearMap.sub_apply,LinearMap.add_apply,LinearMap.smul_apply,
      LinearMap.comp_apply,Prod.fst_add,Prod.snd_add,Pi.add_apply,map_add,smul_eq_mul]
    ring
  map_smul' t x := by
    apply LinearMap.ext
    intro M
    simp only [sideTerms,LinearMap.sub_apply,LinearMap.add_apply,LinearMap.smul_apply,
      LinearMap.comp_apply,Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,map_smul,smul_eq_mul,
      RingHom.id_apply]
    ring

end Rank41.Extra

#print axioms Rank41.Extra.allowed_iff
