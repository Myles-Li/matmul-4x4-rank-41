import VerticalCost

/-! # The radial count on a subspace of the coefficient space -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r} {d : Chart t}
open CoefficientRankSum RectangularCompletion


namespace FrameSum
variable (t : Twv.Frame r) (U : Submodule ℂ r.pairSpace)

def restrictCombinations : (V →ₗ[ℂ] U) →ₗ[ℂ] Combinations r :=
  LinearMap.compRight ℂ U.subtype

def projection := (projected t).comp (restrictCombinations U)

theorem kernel_count :
    2 * finrank ℂ (LinearMap.ker (projection t U)) ≤ finrank ℂ U := by
  let _ := Module.addCommMonoidToAddCommGroup ℂ (M := r.pairSpace)
  let _ := Module.addCommMonoidToAddCommGroup ℂ (M := ↥U)
  let K := LinearMap.ker (projection t U)
  let _ := Module.addCommMonoidToAddCommGroup ℂ (M := ↥K)
  let L : K →ₗ[ℂ] LinearMap.ker (projected t) :=
    ((restrictCombinations U).domRestrict K).codRestrict _ fun u => u.property
  have m : Function.Injective L := by
    intro x y h
    exact Subtype.ext (LinearMap.ext fun c =>
      Subtype.ext (LinearMap.congr_fun (congrArg Subtype.val h) c))
  obtain ⟨a,q⟩ := normalized_dot r.g.toFrame.left_ne
  obtain ⟨b,l⟩ := dot_form r.q
  have e := injective t (a := a) (b := b) (by rwa [dotProduct_comm])
    (by rw [dotProduct_comm,← l,r.pure.qx]) (by rw [dotProduct_comm,← l];exact r.pure.qp)
  let F : (K × K) →ₗ[ℂ] U :=
    ((LinearMap.applyₗ a).domRestrict K).coprod ((LinearMap.applyₗ b).domRestrict K)
  have i : Function.Injective F := by
    rintro ⟨x,y⟩ ⟨z,w⟩ h
    have c : atTwo t a b (L x,L y) = atTwo t a b (L z,L w) := congrArg Subtype.val h
    exact Prod.ext (m (congrArg Prod.fst (e c))) (m (congrArg Prod.snd (e c)))
  have v := LinearMap.finrank_le_finrank_of_injective i
  rw [finrank_prod,← two_mul] at v
  exact v

theorem class_count : 7 * finrank ℂ U ≤ 2 * finrank ℂ (LinearMap.range (projection t U)) := by
  let _ := Module.addCommMonoidToAddCommGroup ℂ (M := r.pairSpace)
  let _ := Module.addCommMonoidToAddCommGroup ℂ (M := ↥U)
  have h := (projection t U).finrank_range_add_finrank_ker
  rw [finrank_linearMap,dimV] at h
  exact (show ∀ a b c : ℕ, a+b=4*c → 2*b≤c → 7*c≤2*a by intros;omega) _ _ _ h
    (kernel_count t U)

end FrameSum

end Rank41.Ten

#print axioms Rank41.Ten.FrameSum.class_count
