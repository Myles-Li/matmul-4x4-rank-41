import HorizontalCover

/-! # Two scalar tensors correct the unrestricted component -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r} {d : Chart t}
open CoefficientRankSum RectangularCompletion


theorem Chart.Jump.repair (g : d.Jump) {R : Tensor 40} (h : ∀ a, R a ∈ muted t d.j) :
    ∃ Z ∈ cut t d.j, ∃ U ∈ cut t d.j, ∃ M N : firstSlot r, ∀ a,
      R a = Z (vecMul a M.val) + U (vecMul a N.val) := by
  obtain ⟨Z,U,p,q,l⟩ := g.cover
  let C := Z.coprod U
  let _ := Module.addCommMonoidToAddCommGroup ℂ (M := ↥(LinearMap.range C))
  obtain ⟨s,e⟩ := C.rangeRestrict.exists_rightInverse_of_surjective C.range_rangeRestrict
  let L := s.comp (R.codRestrict (LinearMap.range C) fun a => l (h a))
  obtain ⟨M,m⟩ := p.fill (R := Z.comp ((LinearMap.fst ℂ V V).comp L)) (fun _ => ⟨_,rfl⟩)
  obtain ⟨N,n⟩ := q.fill (R := U.comp ((LinearMap.snd ℂ V V).comp L)) (fun _ => ⟨_,rfl⟩)
  refine ⟨_,p.scalar,_,q.scalar,M,N,fun a => ?_⟩
  rw [← m,← n]
  have b : C.rangeRestrict (L a) = ⟨R a,l (h a)⟩ := LinearMap.congr_fun e ⟨R a,l (h a)⟩
  exact congrArg Subtype.val b.symm

end Rank41.Ten

#print axioms Rank41.Ten.Chart.Jump.repair
