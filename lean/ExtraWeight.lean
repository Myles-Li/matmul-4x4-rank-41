import ExtraCircuit
import MinorPhysical

/-! # The dimension cost of dropping a set of labels -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter

variable {n : ℕ} {r : Radial n} {b : V} {B : r.pairSpace} {w : Words n}


open Poles

def weighted (r : Radial n) (b : V) (B : r.pairSpace) : Quad →ₗ[ℂ] Words n :=
  LinearMap.pi fun i => (r.F.right i B.val / r.F.left i r.X) •
    (reads r b i).comp (LinearMap.applyₗ (reads r b i))

theorem weighted_apply (Q : Quad) (i : Fin n) : weighted r b B Q i =
    r.F.right i B.val / r.F.left i r.X * reads r b i (Q (reads r b i)) := rfl

theorem weighted_blend (x y : T) :
    weighted r b B (blend x y) = (2 : ℂ) • r.scale (r.panel b y) (r.shot b B x) := by
  funext i
  rw [weighted_apply,blend_apply,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,
    Pi.smul_apply,smul_eq_mul,scale_apply,shot_apply,send_apply,reads_apply,reads_apply]
  ring

namespace Point
variable {s : Split r} (p : Point r s b)
include p

theorem embed (m : B ∈ r.onPlane b) (nb : B ≠ 0) {D : Submodule ℂ T} :
    finrank ℂ ((blends D).map (weighted r b B)) = finrank ℂ (blends D) := by
  have e : blends D ⊓ LinearMap.ker (weighted r b B) = ⊥ := by
    apply bot_unique
    rintro Q ⟨h,k⟩
    rw [← p.local_zero m nb]
    refine ⟨blends_sym _ h,?_⟩
    intro i hi
    by_cases a : i ∈ r.I
    · exact r.panel_off p.g _ _ i (r.silent i a)
    have z := congrFun (LinearMap.mem_ker.mp k) i
    rw [weighted_apply,Pi.zero_apply] at z
    exact (mul_eq_zero.mp z).resolve_left (div_ne_zero hi (r.active_nonzero _ a))
  have x := Twv.balance (blends D) (weighted r b B)
  rwa [e,finrank_bot,add_zero] at x

theorem squeeze (m : B ∈ r.onPlane b) (nb : B ≠ 0) (J : Finset (Fin n))
    {D : Submodule ℂ T} (h : ∀ x ∈ D, ∀ i ∈ J, r.shot b B x i = 0) :
    finrank ℂ (blends D) ≤ finrank ℂ (outKer r.F J) + 1 := by
  obtain ⟨_,M,k⟩ := p.ready b
  let U := (blends D).map (weighted r b B)
  have sub : U ≤ supportedOff J ⊓ (line M).comap (out r.F) := by
    apply Submodule.map_le_iff_le_comap.mpr
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,y,rfl⟩
    rw [SetLike.mem_coe,Submodule.mem_comap,weighted_blend]
    apply Submodule.smul_mem
    refine ⟨(off_iff _ _).mpr (fun i hi => by rw [scale_apply,h _ hx i hi,mul_zero]),?_⟩
    change heat r b B x y ∈ line M
    rw [s.heat_value p.g p.ready m,k]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  have up : U.map (out r.F) ≤ line M := Submodule.map_le_iff_le_comap.mpr (sub.trans inf_le_right)
  have v : U ⊓ LinearMap.ker (out r.F) ≤ outKer r.F J :=
    fun w hw => (outKer_mem _ _ _).mpr ⟨hw.2,(off_iff _ _).mp (sub hw.1).1⟩
  have a := (Submodule.finrank_mono up).trans (line_le M)
  have u := Submodule.finrank_mono v
  have j := Twv.balance U (out r.F)
  rw [show finrank ℂ U = _ from p.embed (D := D) m nb] at j
  exact j.symm.le.trans ((Nat.add_le_add a u).trans (Nat.add_comm _ _).le)

end Point

end Rank41.Extra

#print axioms Rank41.Extra.Point.embed
#print axioms Rank41.Extra.Point.squeeze
