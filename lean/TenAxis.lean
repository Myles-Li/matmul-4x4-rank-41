import TrioFinish

/-! # Kernels of the normalized slices -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r}


structure System (t : Twv.Frame r) : Prop where
  dim : finrank ℂ r.pairSpace = 4
  no : ¬ r.HasPair
  two : r.I.card = 2
  closed : t.Closed
  wide : Wide r.F r.y
  loss : finrank ℂ (LinearMap.ker t.res) = 2
  live : finrank ℂ t.live = 2
  clear : t.nullRows = ⊥
  size : finrank ℂ t.pool = 10

variable {X : Type} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]

theorem kernel_eigen {A B : End ℂ X} {u : X} (nu : u ≠ 0) (bu : B u = 0)
    (stable : ∀ x ∈ LinearMap.ker B, A x ∈ LinearMap.ker B) :
    Eigenline A B := by
  have : Nontrivial (LinearMap.ker B) := Submodule.nontrivial_iff_ne_bot.mpr (by
    intro e
    have h : u ∈ LinearMap.ker B := bu
    rw [e,Submodule.mem_bot] at h
    exact nu h)
  obtain ⟨a,ha⟩ := End.exists_eigenvalue (A.restrict stable)
  obtain ⟨x,hx⟩ := ha.exists_hasEigenvector
  exact ⟨x.val,fun e => hx.2 (Subtype.ext e),a,0,
    congrArg Subtype.val hx.apply_eq_smul, (LinearMap.mem_ker.mp x.property).trans
      (zero_smul ℂ x.val).symm⟩

namespace System
variable (g : System t) {c d : V}

include g in
theorem slice_two (ne : ¬ Eigenline (t.A c) (t.A d)) {u : r.pairSpace}
    (nu : u ≠ 0) (bu : t.A d u = 0) : 2 ≤ rk (t.A d) := by
  by_contra! sm
  apply ne
  apply kernel_eigen nu bu
  intro x h
  change t.A d (t.A c x) = 0
  by_contra k
  let v := t.A d (t.A c x)
  have e : t.res v = 0 := by
    dsimp only [v]
    rw [t.res_switch,LinearMap.mem_ker.mp h,map_zero,map_zero]
  have l : finrank ℂ (LinearMap.range (t.A d)) = 1 :=
    le_antisymm (Nat.le_of_lt_succ sm) (positive_sub (by
      intro z
      apply k
      have m : v ∈ LinearMap.range (t.A d) := ⟨_,rfl⟩
      rwa [z,Submodule.mem_bot] at m))
  have n : v ∈ t.nullRows := by
    apply (t.null_iff _).mpr
    intro b
    dsimp only [v]
    rw [t.res_switch]
    obtain ⟨a,q⟩ := line_scale l (show v ∈ LinearMap.range (t.A d) from ⟨_,rfl⟩)
      k (show t.A d (t.A b (t.A c x)) ∈ LinearMap.range (t.A d) from ⟨_,rfl⟩)
    rw [← q,map_smul,e,smul_zero]
  rw [g.clear,Submodule.mem_bot] at n
  exact k n

end System

end Rank41.Ten

#print axioms Rank41.Ten.kernel_eigen
#print axioms Rank41.Ten.System.slice_two
