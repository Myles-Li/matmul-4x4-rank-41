import TwvStableThree

/-! # A faithful member supported on a plane -/

noncomputable section
namespace Rank41.Twv
open Module Matrix Rank41.Incidence Rank41.Radial
open Pencil Restriction CoefficientRankSum RectangularCompletion

variable {r : Radial 40} {D : Submodule ℂ V}

namespace Frame
variable (t : Frame r)

open Motion Extn

theorem stable_seed (s : t.Stable) (p : 0 < finrank ℂ (LinearMap.ker t.res)) (no : ¬ r.HasPair) :
    ∃ u ∈ LinearMap.ker t.res, finrank ℂ (LinearMap.range (t.A.flip u)) ≤ 2 ∧
      ∀ M ∈ firstSlot r, send r.F M u.val = 0 → M = 0 := by
  let K := LinearMap.ker t.res
  let : AddCommGroup K := Module.addCommMonoidToAddCommGroup ℂ
  let g (c : V) : K →ₗ[ℂ] K := ((t.A c).domRestrict K).codRestrict K
    (fun u => s _ u.property c)
  obtain ⟨d,c,_,hc,hd,q,w⟩ := faithful_line r t.cov no general_all
  have fre (z : ℂ) : FreeRow r.y (d+z • c) := by
    obtain ⟨v,hy,cv,dv⟩ := hd
    exact ⟨v,hy,by rw [add_dotProduct,smul_dotProduct,cv,smul_zero,add_zero]; exact dv⟩
  obtain ⟨u,b,n,z,h,m⟩ : ∃ (u : K) (b : V), u ≠ 0 ∧ t.A b u.val = 0 ∧
      FreeRow r.y b ∧ Entire r b := by
    rcases singular_member (g c) (g d) p le_rfl with ⟨u,n,l⟩ | ⟨v,u,n,l⟩
    · exact ⟨u,c,n,congrArg Subtype.val l,hc,q⟩
    refine ⟨u,d + -v • c,n,?_,fre _,w _⟩
    rw [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
      show t.A d u.val = v • t.A c u.val from congrArg Subtype.val l,neg_smul,add_neg_cancel]
  refine ⟨u.val,u.property,?_,?_⟩
  · have a : normalSpace r.y b ≤ LinearMap.ker (t.A.flip u.val) :=
      sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr (t.read_y _))
        ((Submodule.span_singleton_le_iff_mem _ _).mpr z)
    have v := Submodule.finrank_mono a
    rw [dim_normalSpace r.g.toFrame.right_ne h] at v
    have k := (t.A.flip u.val).finrank_range_add_finrank_ker
    rw [dimV] at k
    exact (show ∀ a b : ℕ, 2≤b → a+b=4 → a≤2 by intros;omega) _ _ v k
  intro M l eq
  by_contra bad
  have a : M ∈ firstDomain r := ⟨(first_iff.mp l).1,(first_iff.mp l).2⟩
  apply m ⟨M,a⟩ (fun f => bad (congrArg Subtype.val f)) u.val
    (fun e => n (Subtype.ext e)) _ eq
  rw [Radial.onPlane,LinearMap.mem_ker,← t.read,z,map_zero]

end Frame

end Rank41.Twv

#print axioms Rank41.Twv.Frame.stable_seed
