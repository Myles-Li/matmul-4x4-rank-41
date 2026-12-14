import TenInject

/-! # Counts of homogeneous forms in four variables -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r}


abbrev Ring4 := MvPolynomial (Fin 4) ℂ
abbrev forms (n : ℕ) : Submodule ℂ Ring4 := MvPolynomial.homogeneousSubmodule (Fin 4) ℂ n

instance forms_finite (n : ℕ) : Module.Finite ℂ (forms n) :=
  Module.Finite.iff_fg.mpr (MvPolynomial.homogeneousSubmodule_fg (Fin 4) ℂ n)

theorem dim_forms (n : ℕ) : finrank ℂ (forms n) = (4 + n - 1).choose n := by
  let D := {d : Fin 4 →₀ ℕ | d.degree = n}
  let h : _root_.Sym (Fin 4) n ≃ D := _root_.Sym.equivNatSum (Fin 4) n
  let _ := Fintype.ofEquiv _ h
  unfold forms
  rw [MvPolynomial.homogeneousSubmodule_eq_finsupp_supported]
  let e := AddMonoidAlgebra.supportedEquivFinsupp (R := ℂ) (S := ℂ) D
  rw [e.finrank_eq,Module.finrank_finsupp_self,Fintype.card_congr h.symm,
    _root_.Sym.card_sym_eq_choose,Fintype.card_fin]

abbrev Duo := Ring4 × Ring4
abbrev binary (n : ℕ) : Submodule ℂ Duo := (forms n).prod (forms n)

def pairEquiv {X Y : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    (U : Submodule ℂ X) (W : Submodule ℂ Y) : U.prod W ≃ₗ[ℂ] U × W where
  toFun x := (⟨x.val.1,x.property.1⟩,⟨x.val.2,x.property.2⟩)
  invFun x := ⟨(x.1.val,x.2.val),x.1.property,x.2.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

instance binary_finite (n : ℕ) : Module.Finite ℂ (binary n) :=
  Module.Finite.equiv (pairEquiv (forms n) (forms n)).symm

theorem dim_binary (n : ℕ) : finrank ℂ (binary n) = 2 * (4 + n - 1).choose n := by
  rw [binary,(pairEquiv _ _).finrank_eq,finrank_prod,dim_forms,two_mul]

theorem mul_forms {n m : ℕ} {f g : Ring4} (a : f ∈ forms n) (b : g ∈ forms m) :
    f * g ∈ forms (n + m) := MvPolynomial.IsHomogeneous.mul a b

end Rank41.Ten

#print axioms Rank41.Ten.dim_forms
#print axioms Rank41.Ten.dim_binary
#print axioms Rank41.Ten.mul_forms
