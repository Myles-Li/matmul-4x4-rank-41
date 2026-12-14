import CohortPlaneSum

/-! # Fourteen independent coefficient classes modulo physical words -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r} 
open CoefficientRankSum RectangularCompletion
open scoped Classical


namespace FrameSum
variable (t : Twv.Frame r)

theorem all_zero {C : Combinations r} (h : ∀ a, t.R r.X (C a) = 0 ∧ t.R r.P (C a) = 0) :
    C = 0 := by
  apply LinearMap.ext
  intro a
  apply t.row_inj
  rw [LinearMap.zero_apply,map_zero]
  exact Prod.ext (h a).1 (h a).2

def atTwo (a b : V) :
    (LinearMap.ker (projected t) × LinearMap.ker (projected t)) →ₗ[ℂ] r.pairSpace :=
  ((LinearMap.applyₗ a).domRestrict (LinearMap.ker (projected t))).coprod
    ((LinearMap.applyₗ b).domRestrict (LinearMap.ker (projected t)))

theorem injective {a b : V} (v : a ⬝ᵥ r.x = 1) (u : b ⬝ᵥ r.x = 0) (p : b ⬝ᵥ r.p ≠ 0) :
    Function.Injective (atTwo t a b) := by
  let _ := Module.addCommMonoidToAddCommGroup ℂ (M := r.pairSpace)
  let _ := Module.addCommMonoidToAddCommGroup ℂ (M := ↥(LinearMap.ker (projected t)))
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨A,B⟩ h
  change A.val a + B.val b = 0 at h
  obtain ⟨j,e⟩ := kernel_pair t A.property
  obtain ⟨k,f⟩ := kernel_pair t B.property
  have w := congrArg (t.R r.X) h
  rw [map_add,map_zero,(e a).1,(f b).1,v,u,one_smul,zero_smul,add_zero] at w
  have z := congrArg (t.R r.P) h
  rw [map_add,map_zero,(e a).2,(f b).2,w,smul_zero,zero_add] at z
  have q := (smul_eq_zero.mp z).resolve_left p
  exact Prod.ext (Subtype.ext (all_zero t (C := A.val) (fun c => by
    rw [(e c).1,(e c).2,w,smul_zero,smul_zero];exact ⟨rfl,rfl⟩)))
    (Subtype.ext (all_zero t (C := B.val) (fun c => by
      rw [(f c).1,(f c).2,q,smul_zero,smul_zero];exact ⟨rfl,rfl⟩)))

theorem fourteen (k : finrank ℂ r.pairSpace = 4) : 14 ≤ finrank ℂ (LinearMap.range (projected t)) := by
  let _ := Module.addCommMonoidToAddCommGroup ℂ (M := r.pairSpace)
  let _ := Module.addCommMonoidToAddCommGroup ℂ (M := Combinations r)
  obtain ⟨a,q⟩ := normalized_dot r.g.toFrame.left_ne
  obtain ⟨b,l⟩ := dot_form r.q
  have v := LinearMap.finrank_le_finrank_of_injective (injective t
    (a := a) (b := b) (by rwa [dotProduct_comm]) (by rw [dotProduct_comm,← l,r.pure.qx])
    (by rw [dotProduct_comm,← l];exact r.pure.qp))
  rw [finrank_prod,k] at v
  have d := (projected t).finrank_range_add_finrank_ker
  rw [finrank_linearMap,k,dimV] at d
  omega

end FrameSum

end Rank41.Ten

#print axioms Rank41.Ten.FrameSum.fourteen
