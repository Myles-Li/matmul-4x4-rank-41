import TrioLabels

/-! # At least four free first inputs, and six for distinct kernel hyperplanes -/

noncomputable section
namespace Rank41.Radial.Quint
open Module Matrix Rank41.Incidence Restriction Pencil
open CoefficientRankSum RectangularCompletion Twv

variable {r s : Radial 40} {h k : V}

namespace Trio
variable (a : Trio r s h k)


theorem mixed {x y : V} (e : vecMulVec a.z x + vecMulVec a.w y = 0) : x = 0 ∧ y = 0 := by
  have n : a.i₀ ≠ a.i₁ := fun t => a.diff (congrArg a.t t)
  have p := congrArg (vecMul (a.u a.i₀)) e
  have q := congrArg (vecMul (a.u a.i₁)) e
  rw [vecMul_add,vecMul_vecMulVec,vecMul_vecMulVec,a.zero₁ n,zero_smul,add_zero,vecMul_zero] at p
  rw [vecMul_add,vecMul_vecMulVec,vecMul_vecMulVec,a.zero₀ n.symm,zero_smul,zero_add,
    vecMul_zero] at q
  exact ⟨(smul_eq_zero.mp p).resolve_left a.nz₀,(smul_eq_zero.mp q).resolve_left a.nz₁⟩

theorem size_inputs (U W : Submodule ℂ V)
    (p : ∀ x ∈ U, vecMulVec a.z x ∈ a.remaining)
    (q : ∀ y ∈ W, vecMulVec a.w y ∈ a.remaining) :
    finrank ℂ U + finrank ℂ W ≤ finrank ℂ a.remaining := by
  let f := ((rowOuter a.z).domRestrict U).coprod ((rowOuter a.w).domRestrict W)
  have j : Function.Injective f := by
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨x,y⟩ e
    have t := a.mixed (x := x.val) (y := y.val) e
    exact Prod.ext (Subtype.ext t.1) (Subtype.ext t.2)
  have d : LinearMap.range f ≤ a.remaining := by
    rintro _ ⟨⟨x,y⟩,rfl⟩
    exact a.remaining.add_mem (p _ x.property) (q _ y.property)
  have b := Submodule.finrank_mono d
  rwa [LinearMap.finrank_range_of_inj j,finrank_prod] at b

theorem four (p : Augmented r.F r.y) : 4 ≤ finrank ℂ a.remaining := by
  have two (f g : Functional) : 2 ≤ finrank ℂ (LinearMap.ker (f.prod g)) := by
    have b := (f.prod g).finrank_range_add_finrank_ker
    have c := (LinearMap.range (f.prod g)).finrank_le
    rw [dimV] at b
    rw [finrank_prod,finrank_self] at c
    omega
  exact (Nat.add_le_add (two a.f a.S) (two a.g a.R)).trans
    (a.size_inputs _ _ (fun _ m => a.keeps₀ p (congrArg Prod.fst (LinearMap.mem_ker.mp m))
      (fun _ => congrArg Prod.snd (LinearMap.mem_ker.mp m))) (fun _ m =>
        a.keeps₁ p (congrArg Prod.fst (LinearMap.mem_ker.mp m))
          (fun _ => congrArg Prod.snd (LinearMap.mem_ker.mp m))))

theorem ker_size {f : Functional} (e : f r.y ≠ 0) : finrank ℂ (LinearMap.ker f) = 3 := by
  have t : Function.Surjective f := fun c => ⟨(c/f r.y) • r.y,
    by rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ e]⟩
  have u := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr t,finrank_top,finrank_self,dimV] at u
  exact Nat.add_left_cancel (n := 1) u

theorem same_kernel (p : Augmented r.F r.y) (n : finrank ℂ a.remaining ≤ 5) :
    LinearMap.ker a.f = LinearMap.ker a.g := by
  have b := ker_size a.nonzero.1
  have c := ker_size a.nonzero.2
  by_contra m
  have u : ¬ LinearMap.ker a.f ≤ LinearMap.ker a.g := fun s =>
    m (Submodule.eq_of_le_of_finrank_le s (c.le.trans b.ge))
  have w : ¬ LinearMap.ker a.g ≤ LinearMap.ker a.f := fun s =>
    m (Submodule.eq_of_le_of_finrank_le s (b.le.trans c.ge)).symm
  have t := (a.size_inputs (LinearMap.ker a.f) (LinearMap.ker a.g)
    (fun _ e => a.keeps₀ p e (fun q => (u q).elim))
    (fun _ e => a.keeps₁ p e (fun q => (w q).elim))).trans n
  rw [b,c] at t
  contradiction

end Trio

end Rank41.Radial.Quint

#print axioms Rank41.Radial.Quint.Trio.four
#print axioms Rank41.Radial.Quint.Trio.same_kernel
