import OrbitSpan

/-! # The simultaneous orbit of the two identity maps -/

noncomputable section
namespace Rank41.Cyclic
open Module Matrix Rank41.Incidence Rank41.Radial
open Pencil Restriction Twv
open Rank41.Seven (Action axis switch_rank line_comparison common_image)

variable {D U X : Type} [AddCommGroup D] [Module ℂ D] [FiniteDimensional ℂ D]
  [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
  [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X] {y : V}


namespace Motion
variable (p : Motion D y) (q : Motion U y)

abbrev Pair (D U : Type) [AddCommGroup D] [Module ℂ D] [AddCommGroup U] [Module ℂ U] :=
  End ℂ D × End ℂ U

def joint : Motion (Pair D U) y where
  T :=
    { toFun a := ((p.T a).lcomp ℂ D).prodMap (LinearMap.compRight ℂ (q.T a))
      map_add' := by
        intro a b
        apply LinearMap.ext
        intro x
        apply Prod.ext
        · apply LinearMap.ext
          intro t
          change x.1 (p.T (a+b) t) = x.1 (p.T a t) + x.1 (p.T b t)
          rw [map_add,LinearMap.add_apply,map_add]
        exact LinearMap.ext fun t => LinearMap.congr_fun (map_add q.T a b) (x.2 t)
      map_smul' := by
        intro c a
        apply LinearMap.ext
        intro x
        apply Prod.ext
        · apply LinearMap.ext
          intro t
          change x.1 (p.T (c • a) t) = c • x.1 (p.T a t)
          rw [map_smul,LinearMap.smul_apply,map_smul]
        exact LinearMap.ext fun t => LinearMap.congr_fun (map_smul q.T c a) (x.2 t) }
  unit x := Prod.ext (LinearMap.ext fun t => congrArg x.1 (p.unit t))
    (LinearMap.ext fun t => q.unit (x.2 t))
  comm a b x := Prod.ext (LinearMap.ext fun t => congrArg x.1 (p.comm b a t))
    (LinearMap.ext fun t => q.comm a b (x.2 t))

abbrev ringSpace := (p.joint q).orbit (LinearMap.id, LinearMap.id)

def regular : Model (p.ringSpace q) y := (p.joint q).cyclic (LinearMap.id,LinearMap.id)

def sample (u : U) : p.ringSpace q →ₗ[ℂ] U :=
  (LinearMap.applyₗ u).comp ((LinearMap.snd ℂ (End ℂ D) (End ℂ U)).domRestrict _)

def test (l : Dual ℂ D) : D →ₗ[ℂ] Dual ℂ (p.ringSpace q) :=
  (LinearMap.compRight ℂ l |>.comp ((LinearMap.fst ℂ (End ℂ D) (End ℂ U)).domRestrict _)).flip

theorem sample_equivariant (u : U) :
    (p.regular q).Intertwines q (p.sample q u) := fun _ _ => rfl

theorem test_equivariant (l : Dual ℂ D) :
    p.Intertwines (p.regular q).dual (p.test q l) := fun _ _ => rfl

end Motion

end Rank41.Cyclic

#print axioms Rank41.Cyclic.Motion.test_equivariant
#print axioms Rank41.Cyclic.Motion.sample_equivariant
