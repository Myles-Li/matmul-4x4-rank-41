import SevenNet

/-! # Symmetric pairings on the seven-dimensional space -/

noncomputable section
namespace Rank41.Seven
open Module Matrix Rank41.Incidence Rank41.Radial
open Pencil Restriction Twv

variable {C : Submodule ℂ (End ℂ V)} {y : V}

abbrev Covect (C : Submodule ℂ (End ℂ V)) := C →ₗ[ℂ] ℂ
abbrev Pairing (C : Submodule ℂ (End ℂ V)) := Covect C →ₗ[ℂ] C

def reciprocal (C : Submodule ℂ (End ℂ V)) : Submodule ℂ (Pairing C) where
  carrier := {Q | ∀ l m : Covect C, l (Q m) = m (Q l)}
  zero_mem' _ _ := by simp
  add_mem' {Q W} h k l m := by simp only [LinearMap.add_apply,map_add,h l m,k l m]
  smul_mem' t Q h l m := by simp only [LinearMap.smul_apply,map_smul,h l m]

def exchange (l m : Covect C) : Pairing C →ₗ[ℂ] ℂ :=
  l.comp (LinearMap.applyₗ m) - m.comp (LinearMap.applyₗ l)

theorem Net.lower (g : Net C y) : 28 ≤ finrank ℂ (reciprocal C) := by
  let : AddCommGroup C := Module.addCommMonoidToAddCommGroup ℂ
  have d : finrank ℂ (Covect C) = 7 := by
    change finrank ℂ (C →ₗ[ℂ] ℂ) = 7
    rw [finrank_linearMap,finrank_self,mul_one,g.dim]
  let b := finBasisOfFinrankEq ℂ (Covect C) d
  let f := LinearMap.pi (fun i : PairsOf 7 => exchange (b i.val.1) (b i.val.2))
  have l : LinearMap.ker f ≤ reciprocal C := by
    intro Q m
    have k (i j : Fin 7) (u : i < j) : b i (Q (b j)) = b j (Q (b i)) :=
      sub_eq_zero.mp (congrFun (LinearMap.mem_ker.mp m) ⟨(i,j),u⟩)
    have h (i j : Fin 7) : b i (Q (b j)) = b j (Q (b i)) := by
      rcases lt_trichotomy i j with v|rfl|v
      · exact k _ _ v
      · rfl
      exact (k _ _ v).symm
    intro v w
    have a (i) : b i (Q w) = w (Q (b i)) := by
      rw [← b.sum_repr w,map_sum,map_sum,LinearMap.sum_apply]
      exact Finset.sum_congr rfl fun j _ => by rw [map_smul,map_smul,h,LinearMap.smul_apply]
    rw [← b.sum_repr v,map_sum,map_sum,LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul,map_smul,LinearMap.smul_apply,a]
  have u := f.finrank_range_add_finrank_ker
  have z := Submodule.finrank_le (LinearMap.range f)
  rw [finrank_pi,show Fintype.card (PairsOf 7) = 21 by decide] at z
  have a : finrank ℂ (Pairing C) = 49 := by
    change finrank ℂ (Covect C →ₗ[ℂ] C) = 49
    rw [finrank_linearMap,d,g.dim]
  rw [a] at u
  apply le_trans _ (Submodule.finrank_mono l)
  omega

end Rank41.Seven

#print axioms Rank41.Seven.Net.lower
