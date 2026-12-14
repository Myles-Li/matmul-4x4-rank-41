import NineTransverse

/-! # Coordinates for the seven-dimensional commuting action -/

noncomputable section
namespace Rank41.Nine
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv
open CoefficientRankSum RectangularCompletion

variable {r s : Radial 40} {t : Twv.Frame r}


variable {U : Type} [AddCommGroup U] [Module ℂ U]

namespace Section
variable (d : Section r s t) (A B : End ℂ U)

def moves : V →ₗ[ℂ] End ℂ U where
  toFun v := (d.coords v).1 • LinearMap.id + (d.coords v).2.2.1 • A + (d.coords v).2.2.2 • B
  map_add' a b := by simp only [map_add,Prod.fst_add,Prod.snd_add,add_smul];abel
  map_smul' c a := by simp only [map_smul,Prod.smul_fst,Prod.smul_snd,smul_add,smul_smul,
    smul_eq_mul,RingHom.id_apply]

theorem shift (v : V) (x : U) : d.moves A B v x =
    (d.coords v).1 • x + (d.coords v).2.2.1 • A x + (d.coords v).2.2.2 • B x := by
  simp only [moves,LinearMap.coe_mk,AddHom.coe_mk,LinearMap.add_apply,LinearMap.smul_apply,
    LinearMap.id_apply]

theorem moves_y (x : U) : d.moves A B r.y x = x := by simp [d.shift,d.coord_y]
theorem moves_d (x : U) : d.moves A B s.d x = A x := by simp [d.shift,d.coord_d]
theorem moves_e (x : U) : d.moves A B s.e x = B x := by simp [d.shift,d.coord_e]

theorem moves_comm (h : ∀ x, A (B x) = B (A x)) (a b : V) (x : U) :
    d.moves A B a (d.moves A B b x) = d.moves A B b (d.moves A B a x) := by
  have p : A (d.moves A B b x) = d.moves A B b (A x) := by
    simp only [d.shift,map_add,map_smul,h]
  have q : B (d.moves A B b x) = d.moves A B b (B x) := by
    simp only [d.shift,map_add,map_smul,h]
  rw [d.shift A B a,d.shift A B a,map_add,map_add,map_smul,map_smul,map_smul,p,q]

end Section

abbrev X := Fin 7 → ℂ

theorem dimX : finrank ℂ X = 7 := by simp [X]

structure Model (t : Twv.Frame r) extends Cyclic.Model X r.y where
  p : X →ₗ[ℂ] Tensor 40
  sur : LinearMap.range p = layer t
  zero : p z = 0
  nz : z ≠ 0
  at_y : ∀ a x, p (T a x) r.y = p x a

end Rank41.Nine

#print axioms Rank41.Nine.Section.moves_comm
