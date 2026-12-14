import ExtraVisible
import ExtraDue

/-! # Strict estimates for missed labels outside the exceptional set -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter

open Poles
variable {r : Radial 40} {s : Split r} {b : V} {B : r.pairSpace} {J : Finset (Fin 40)}


open Minor
variable {z : V}

theorem no_units {U : Submodule ℂ (Words 40)} (sharp : Sharp r.F z)
    (h : LinearMap.range (Cub.reads r.F J z) ≤ U) (zero : finrank ℂ U = 0) : J = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro i hi
  apply never_zero r i
  apply sharp.sees
  intro x
  have t : Cub.reads r.F J z x ∈ U := h ⟨x,rfl⟩
  rw [Submodule.finrank_eq_zero.mp zero,Submodule.mem_bot] at t
  exact test_zero.mp t i hi

structure Guarded (r : Radial 40) (s : Split r) (b z : V) : Prop where
  trial : Trial r s
  free : FreeRow r.y b
  o : Outside (Minor.walls r.F) r.y
  sharp : Sharp r.F z
  nz : z ≠ 0
  m : z ∈ domain r.y b

namespace Guarded
variable (g : Guarded r s b z)
include g

theorem off_charge (live : Disjoint r.I J) (off : Disjoint s.block J) :
    let d := finrank ℂ ((r.thin b).map (visiblePart r J))
    (d ≤ 2 → charge r b J ≤ 8) ∧
      (d ≤ 1 → charge r b J ≤ 4) ∧ (d = 0 → charge r b J = 0) := by
  let U := (r.thin b).map (visiblePart r J)
  have v (x) (h : x ∈ domain r.y b) : LinearMap.range (Cub.reads r.F J x) ≤ U :=
    show_reads live x h
  have d := domain_dim (r := r) r.g.toFrame.right_ne g.free
  have c : charge r b J ≤ J.card := screen_cap
  dsimp only
  refine ⟨?_,?_,?_⟩
  · intro k
    have t := two_price r.correct g.sharp g.nz g.o d inf_le_left g.m ⟨U,k,v⟩
    by_cases y : J.card = 9
    · exact (by_rank.2 (nine_case g.trial live off y g.sharp g.o g.free g.m k v)).trans
        (by decide)
    omega
  · intro k
    have t := one_price r.correct g.sharp d g.m ⟨U,k,v⟩
    by_cases y : J.card = 5
    · exact (by_rank.1 (narrow_case g.trial live off (Or.inl ⟨y,rfl⟩ : FitSize J.card 2)
        g.sharp ((Submodule.finrank_mono (v z g.m)).trans k) b)).trans (by decide)
    omega
  intro k
  rw [no_units g.sharp (v z g.m) k] at c ⊢
  rw [Finset.card_empty] at c
  exact Nat.eq_zero_of_le_zero c

end Guarded

end Rank41.Extra

#print axioms Rank41.Extra.Guarded.off_charge
