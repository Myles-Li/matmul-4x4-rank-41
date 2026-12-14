import ExtraVelocity

/-! # The two-normal variation law at a general plane -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter

open Poles
variable {r : Radial 40} {s : Split r} {b : V} {B : r.pairSpace} {J : Finset (Fin 40)}


open Minor

def CanShift (s : Split r) (b : V) (B : r.pairSpace) (J : Finset (Fin 40)) :=
  ∀ u v : V, ∃ (H : T →ₗ[ℂ] Mat4) (w : Words 40),
    (∀ x, H x ∈ allowed r.F (place r s.block J)) ∧
    (∀ x, vecMul r.y (H x) + vecMul u (s.H b B x) = 0) ∧
    (∀ x, vecMul b (H x) + vecMul v (s.H b B x) = 0) ∧
    ∀ i : outside (place r s.block J), ∀ x, r.F.right i (H x) =
      w i * r.F.left i (r.panel b x) + unrestricted r B i * r.F.left i (liftPair r b u v x)

theorem derivative_row {k : Index} {y c : V} {z w : restricted r.F k}
    (h : checkBoth r.F k y w + checkBoth r.F k c z = 0) (M : Mat4) :
    vecMul y (w.val.1 M) + vecMul c (z.val.1 M) = 0 :=
  LinearMap.congr_fun (congrArg Prod.fst h) M

theorem Stage.shift (p : Stage s b B) (two : r.I.card = 2)
    (allowedH : ∀ x, s.H b B x ∈ allowed r.F (place r s.block J))
    (good : accepts r.F (place r s.block J) r.y b) : CanShift s b B J := by
  obtain ⟨z,l,h,e,m⟩ := p.record two allowedH
  intro u v
  let _ := Module.addCommMonoidToAddCommGroup ℂ (M := restricted r.F (place r s.block J))
  obtain ⟨w,c,d⟩ := max_lift (checkBoth r.F (place r s.block J)) good l h u v
  refine ⟨deltaH r b u v z w,w.val.2.1,?_,?_,?_,?_⟩
  · intro x
    exact Submodule.add_mem _ (w.property _) (z.property _)
  · intro x
    have a : vecMul r.y (z.val.1 (liftPair r b u v x)) = 0 :=
      LinearMap.congr_fun (congrArg Prod.fst l) _
    rw [deltaH,LinearMap.add_apply,vecMul_add,LinearMap.comp_apply,LinearMap.comp_apply,
      a,add_zero,← e,derivative_row c]
  · intro x
    have a : vecMul b (z.val.1 (liftPair r b u v x)) = 0 :=
      LinearMap.congr_fun (congrArg Prod.fst h) _
    rw [deltaH,LinearMap.add_apply,vecMul_add,LinearMap.comp_apply,LinearMap.comp_apply,
      a,add_zero,← e,derivative_row d]
  intro i x
  rw [← m]
  exact delta_eval i x l c d

end Rank41.Extra

#print axioms Rank41.Extra.Stage.shift
