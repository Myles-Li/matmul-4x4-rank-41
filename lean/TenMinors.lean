import TenDegrees

/-! # Relations among pairs of homogeneous polynomials -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r}


def minor (u v : Duo) := u.1 * v.2 - u.2 * v.1

theorem minor_mem {n m : ℕ} {u v : Duo} (hu : u ∈ binary n) (hv : v ∈ binary m) :
    minor u v ∈ forms (n+m) :=
  (forms _).sub_mem (mul_forms hu.1 hv.2) (mul_forms hu.2 hv.1)

def combine (u v : Duo) : Duo →ₗ[ℂ] Duo where
  toFun w := (w.1 * u.1 + w.2 * v.1, w.1 * u.2 + w.2 * v.2)
  map_add' w z := by
    apply Prod.ext <;> simp only [Prod.fst_add,Prod.snd_add,add_mul] <;> abel
  map_smul' a w := by
    apply Prod.ext <;> simp only [RingHom.id_apply,Prod.smul_fst,Prod.smul_snd,
      smul_mul_assoc,smul_add]

theorem combine_mem {n m : ℕ} {u v w : Duo} (hu : u ∈ binary n) (hv : v ∈ binary n)
    (hw : w ∈ binary m) : combine u v w ∈ binary (m+n) :=
  ⟨(forms _).add_mem (mul_forms hw.1 hu.1) (mul_forms hw.2 hv.1),
    (forms _).add_mem (mul_forms hw.1 hu.2) (mul_forms hw.2 hv.2)⟩

structure Equations where
  f : Duo
  g : Duo
  q : Duo
  p : Duo
  lf : f ∈ binary 1
  lg : g ∈ binary 1
  sq : q ∈ binary 2
  sp : p ∈ binary 2

namespace Equations
variable (e : Equations)

def applyFour : Duo × Duo →ₗ[ℂ] Duo :=
  (combine e.f e.g).coprod (combine e.q e.p)

theorem four_eq (a b : Duo) :
    e.applyFour (a,b) = combine e.f e.g a + combine e.q e.p b := rfl

abbrev sources (n : ℕ) := (binary (n+1)).prod (binary n)

theorem four_mem {n : ℕ} {a : Duo × Duo} (h : a ∈ sources n) :
    e.applyFour a ∈ binary (n+2) :=
  (binary _).add_mem (combine_mem (n := 1) (m := n+1) e.lf e.lg h.1) (combine_mem e.sq e.sp h.2)

end Equations

end Rank41.Ten

#print axioms Rank41.Ten.minor_mem
#print axioms Rank41.Ten.Equations.four_mem
