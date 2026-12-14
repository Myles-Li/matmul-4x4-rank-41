import DoubleSkew

/-! # The skew relations vanish in the symmetric square -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r}


abbrev Triple := ↥(binary 5) × ↥(forms 5)

def pack : binary 5 × binary 5 →ₗ[ℂ] Triple where
  toFun x :=
    (⟨(x.1.val.1 - x.2.val.2,x.1.val.2),
      (forms _).sub_mem x.1.property.1 x.2.property.2,x.1.property.2⟩,
      ⟨x.2.val.1,x.2.property.1⟩)
  map_add' x y := by
    apply Prod.ext
    · apply Subtype.ext
      exact Prod.ext (add_sub_add_comm _ _ _ _) rfl
    rfl
  map_smul' c x := by
    apply Prod.ext
    · apply Subtype.ext
      exact Prod.ext (smul_sub _ _ _).symm rfl
    rfl

theorem pack_onto : Function.Surjective pack := by
  rintro ⟨x,y⟩
  refine ⟨(x,⟨(y.val,0),y.property,(forms 5).zero_mem⟩),?_⟩
  exact Prod.ext (Subtype.ext (Prod.ext (sub_zero _) rfl)) rfl

def dotFour (a b c d : Ring4) (u : Duo × Duo) :=
  u.1.1 * a + u.1.2 * b + (u.2.1 * c + u.2.2 * d)

theorem skew (a b c d f g q p : Ring4) (x : Links) :
    dotFour a b c d (weave f g q p x) = -dotFour f g q p (weave a b c d x) := by
  simp only [dotFour,weave,LinearMap.coe_mk,AddHom.coe_mk]
  ring

namespace Equations
variable (e j : Equations)

def pairMap : Inputs →ₗ[ℂ] Triple :=
  pack.comp ((e.generators 3).prodMap (e.generators 3))

theorem composed (x : Links) :
    (e.pairMap (j.relationsPair x)).1.val =
      (dotFour e.f.1 e.g.1 e.q.1 e.p.1 (weave j.f.2 j.g.2 j.q.2 j.p.2 x) +
        dotFour e.f.2 e.g.2 e.q.2 e.p.2 (weave j.f.1 j.g.1 j.q.1 j.p.1 x),
       dotFour e.f.2 e.g.2 e.q.2 e.p.2 (weave j.f.2 j.g.2 j.q.2 j.p.2 x)) ∧
    (e.pairMap (j.relationsPair x)).2.val =
       -dotFour e.f.1 e.g.1 e.q.1 e.p.1 (weave j.f.1 j.g.1 j.q.1 j.p.1 x) := by
  let a := e.generators 3 (j.rightWeave x)
  let b := e.generators 3 (j.leftWeave x)
  change (a.val.1 - (e.generators 3 (-j.leftWeave x)).val.2,a.val.2) = _ ∧
    (e.generators 3 (-j.leftWeave x)).val.1 = _
  rw [map_neg,Submodule.coe_neg,Prod.snd_neg,Prod.fst_neg,sub_neg_eq_add]
  exact ⟨rfl,rfl⟩

theorem cross (x : Links) :
    e.pairMap (j.relationsPair x) + j.pairMap (e.relationsPair x) = 0 := by
  apply Prod.ext
  · apply Subtype.ext
    rw [Prod.fst_add,Submodule.coe_add,(e.composed j x).1,(j.composed e x).1]
    rw [skew e.f.1 e.g.1 e.q.1 e.p.1,skew e.f.2 e.g.2 e.q.2 e.p.2 j.f.1,
      skew e.f.2 e.g.2 e.q.2 e.p.2 j.f.2]
    exact Prod.ext (by simp only [Prod.fst_add,Prod.fst_zero];abel_nf;rfl) (neg_add_cancel _)
  apply Subtype.ext
  rw [Prod.snd_add,Submodule.coe_add,(e.composed j x).2,(j.composed e x).2,
    skew e.f.1 e.g.1 e.q.1 e.p.1,neg_neg,add_neg_cancel]
  rfl

theorem pair_zero (x : Links) : e.pairMap (e.relationsPair x) = 0 := by
  have h := e.cross e x
  rw [← two_smul ℂ] at h
  exact (smul_eq_zero.mp h).resolve_left two_ne_zero

end Equations

end Rank41.Ten

#print axioms Rank41.Ten.Equations.cross
#print axioms Rank41.Ten.Equations.pair_zero
