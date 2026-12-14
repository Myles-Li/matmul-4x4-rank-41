import TwvSynthesis
import TwvCarry

/-! # Packing the coefficient tests into active squares -/

noncomputable section
namespace Rank41.Twv
open Module Matrix Rank41.Incidence Rank41.Radial
open Pencil Restriction CoefficientRankSum RectangularCompletion

variable {r : Radial 40} {D : Submodule ℂ V}

namespace Frame
variable (t : Frame r)


local instance (t : Frame r) : AddCommGroup t.blank :=
  Module.addCommMonoidToAddCommGroup ℂ

open Coordinates

def unfoldWords (w : t.blank →ₗ[ℂ] Words 40) (s : Words 40) (v : V) :
    Tuples t.blank →ₗ[ℂ] ℂ :=
  ∑ i : Fin 4, (LinearMap.proj i).comp ((atCol v).comp ((out r.F).comp
    ((filterWord s).comp (w.comp (LinearMap.proj i)))))

theorem unfold_at (w : t.blank →ₗ[ℂ] Words 40) (s : Words 40) (v : V) (x : Tuples t.blank) :
    t.unfoldWords w s v x = ∑ i, (out r.F (filterWord s (w (x i))) *ᵥ v) i := by
  rw [unfoldWords,LinearMap.sum_apply]
  rfl

def packing (w : t.blank →ₗ[ℂ] Words 40) :
    Words 40 →ₗ[ℂ] V →ₗ[ℂ] Tuples t.blank →ₗ[ℂ] ℂ where
  toFun s :=
    { toFun := t.unfoldWords w s
      map_add' := fun v z => LinearMap.ext fun x => by
        simp only [LinearMap.add_apply,unfold_at,mulVec_add,Pi.add_apply,Finset.sum_add_distrib]
      map_smul' := fun c v => LinearMap.ext fun x => by
        simp only [LinearMap.smul_apply,unfold_at,mulVec_smul,Pi.smul_apply,Finset.smul_sum,
          RingHom.id_apply] }
  map_add' s u := by
    have h (l : Words 40) : filterWord (s+u) l = filterWord s l + filterWord u l := by
      funext i; simp [filter_eq,add_mul]
    apply LinearMap.ext
    intro v
    apply LinearMap.ext
    intro x
    change t.unfoldWords w (s+u) v x = t.unfoldWords w s v x + t.unfoldWords w u v x
    simp only [unfold_at,h,map_add,add_mulVec,Pi.add_apply,Finset.sum_add_distrib]
  map_smul' c s := by
    have h (l : Words 40) : filterWord (c • s) l = c • filterWord s l := by
      funext i; simp [filter_eq,mul_assoc]
    apply LinearMap.ext
    intro v
    apply LinearMap.ext
    intro x
    change t.unfoldWords w (c • s) v x = c • t.unfoldWords w s v x
    simp only [unfold_at,h,map_smul,smul_mulVec,Pi.smul_apply,Finset.smul_sum]

theorem packed_plain {w : t.blank →ₗ[ℂ] Words 40}
    (h : ∀ T : t.blank, Carries r.F r.i r.j T.val (w T)) (M) (m : M ∈ firstSlot r)
    (N) (l : N ∈ firstSlot r) (v : V) :
    t.packing w (productRead r.F N M) v =
      measured t.readColumn M (t.projectionRows N v) +
      measured t.readColumn N (t.projectionRows M v) := by
  apply LinearMap.ext
  intro x
  change t.unfoldWords w _ v x = _
  simp only [t.unfold_at,LinearMap.add_apply,measured_at,t.projection_eq,
    t.word_square (h _) m l,add_mulVec,← mulVec_mulVec,Pi.add_apply,Finset.sum_add_distrib]

end Frame

end Rank41.Twv

#print axioms Rank41.Twv.Frame.packed_plain
