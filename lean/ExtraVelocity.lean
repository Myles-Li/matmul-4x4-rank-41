import ExtraWitness

/-! # Lifting a motion of both normals to a motion of the physical inputs -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter

open Poles
variable {r : Radial 40} {s : Split r} {b : V} {B : r.pairSpace} {J : Finset (Fin 40)}


open Minor

def liftPair (r : Radial 40) (b u v : V) := r.adjust.comp (tiltPanel r b u v)

theorem lift_cut (u v : V) (x : T) : r.A (liftPair r b u v x) = 0 ∧
    r.N (liftPair r b u v x) = 0 := ⟨r.adjust_A _,r.adjust_N _⟩

theorem test_part {F : Square ℂ (Fin 40)} {k : Index} {y : V} {z : restricted F k}
    (h : checkBoth F k y z = 0) (i : outside k) (x : V) :
    compareMap F k i z (vecMulVec x y) = 0 :=
  LinearMap.congr_fun (congrFun (congrArg Prod.snd h) i) x

theorem tangent_part {F : Square ℂ (Fin 40)} {k : Index} {y u : V} {z w : restricted F k}
    (h : checkBoth F k y w + checkBoth F k u z = 0) (i : outside k) (x : V) :
    compareMap F k i w (vecMulVec x y) + compareMap F k i z (vecMulVec x u) = 0 :=
  LinearMap.congr_fun (congrFun (congrArg Prod.snd h) i) x

variable {u v : V} {k : Index} {z w : restricted r.F k}

theorem evaluate_pair (a : checkBoth r.F k r.y z = 0)
    (h : checkBoth r.F k r.y w + checkBoth r.F k u z = 0)
    (l : checkBoth r.F k b w + checkBoth r.F k v z = 0) (i : outside k) (x : T) :
    compareMap r.F k i w (r.panel b x) + compareMap r.F k i z (liftPair r b u v x) = 0 := by
  rw [rim_eq,liftPair,LinearMap.comp_apply,adjust_eq,map_sub,map_sub,
    map_smul,map_smul,test_part a i r.d,test_part a i r.e,smul_zero,smul_zero,
    sub_zero,sub_zero,tilt_eq,map_add,map_add,add_add_add_comm,tangent_part h,tangent_part l,
    add_zero]

def deltaH (r : Radial 40) (b u v : V) (z w : Record) :=
  w.1.comp (r.panel b) + z.1.comp (liftPair r b u v)

theorem delta_eval (i : outside (place r s.block J)) (x : T)
    {z w : restricted r.F (place r s.block J)}
    (a : checkBoth r.F (place r s.block J) r.y z = 0)
    (h : checkBoth r.F (place r s.block J) r.y w + checkBoth r.F (place r s.block J) u z = 0)
    (l : checkBoth r.F (place r s.block J) b w + checkBoth r.F (place r s.block J) v z = 0) :
    r.F.right i (deltaH r b u v z w x) =
      w.val.2.1 i * r.F.left i (r.panel b x) + z.val.2.1 i * r.F.left i (liftPair r b u v x) := by
  have e := evaluate_pair a h l i x
  simp only [compareMap,LinearMap.coe_mk,AddHom.coe_mk,sideTerms,LinearMap.sub_apply,
    LinearMap.add_apply,LinearMap.comp_apply,LinearMap.smul_apply,smul_eq_mul] at e
  unfold deltaH
  rw [LinearMap.add_apply,map_add,LinearMap.comp_apply,LinearMap.comp_apply]
  have aq : r.F.left (place r s.block J).1 (r.panel b x) = 0 := panel_cut x |>.1
  have nq : r.F.left (place r s.block J).2.1 (r.panel b x) = 0 := panel_cut x |>.2
  have ax : r.F.left (place r s.block J).1 (liftPair r b u v x) = 0 := (lift_cut _ _ x).1
  have nx : r.F.left (place r s.block J).2.1 (liftPair r b u v x) = 0 := (lift_cut _ _ x).2
  rw [aq,nq,ax,nx] at e
  linear_combination e

end Rank41.Extra

#print axioms Rank41.Extra.delta_eval
