import ExtraLift
import ExtraPointwise

/-! # The fixed quotient and the original word -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter

variable {n : ℕ} {r : Radial n} {b : V} {B : r.pairSpace} {w : Words n}


def panelMap (r : Radial n) (b : V) : Words n →ₗ[ℂ] T →ₗ[ℂ] Words n where
  toFun := diagonal (reads r b)
  map_add' u v := LinearMap.ext fun x => funext fun i => add_mul (u i) (v i) (reads r b i x)
  map_smul' c u := LinearMap.ext fun x => funext fun i => mul_assoc c (u i) (reads r b i x)

theorem panel_at (u : Words n) (x : T) (i : Fin n) :
    panelMap r b u x i = u i * reads r b i x := rfl

def direct (r : Radial n) (B : r.pairSpace) : active r :=
  ⟨restore r (divided r B),fun i hi => by
    change r.F.left i r.X * _ = 0
    rw [r.silent _ hi,zero_mul]⟩

theorem direct_at {i : Fin n} (h : i ∉ r.I) :
    (direct r B).val i = r.F.right i B.val := divided_x B i h

theorem direct_eq (g : r.Covered) (b : V) (B : r.pairSpace) :
    panelMap r b (direct r B).val = r.shot b B := by
  apply LinearMap.ext
  intro x
  funext i
  rw [panel_at,shot_apply,send_apply,reads_apply,mul_comm]
  by_cases hi : i ∈ r.I
  · rw [r.panel_off g _ _ i (r.silent i hi),zero_mul,zero_mul]
  rw [direct_at hi]

theorem direct_ne (g : r.Covered) (nb : B ≠ 0) : direct r B ≠ 0 := by
  intro h
  have e := LinearMap.congr_fun (direct_eq g r.y B) (radial 1 0)
  rw [h,Submodule.coe_zero,map_zero,LinearMap.zero_apply,shot_apply,panel_unit] at e
  exact nb (Subtype.ext (r.xinj (e.symm.trans (map_zero _).symm)))

def testMod (r : Radial n) (b : V) (U : Submodule ℂ (Words n)) :
    active r →ₗ[ℂ] T →ₗ[ℂ] (Words n ⧸ U) :=
  (LinearMap.compRight ℂ U.mkQ).comp ((panelMap r b).domRestrict (active r))

theorem testMod_iff {U : Submodule ℂ (Words n)} {v : active r} {x : T} :
    testMod r b U v x = 0 ↔ panelMap r b v.val x ∈ U :=
  Submodule.Quotient.mk_eq_zero _

end Rank41.Extra

#print axioms Rank41.Extra.direct_eq
#print axioms Rank41.Extra.direct_ne
#print axioms Rank41.Extra.testMod_iff
