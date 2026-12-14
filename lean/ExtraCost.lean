import ExtraTrial

/-! # The rank forced on a small set of second readings -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter

open Poles
variable {r : Radial 40} {s : Split r} {b : V} {B : r.pairSpace} {J : Finset (Fin 40)}


open Minor
abbrev sector (r : Radial 40) (J : Finset (Fin 40)) (b : V) (B : r.pairSpace) :=
  (coordinateMap J).comp (r.shot b B)

def FitSize (t d : ℕ) := (t = 5 ∧ d = 2) ∨ (t = 9 ∧ d = 3)

theorem space_cost (d : ℕ) (count : FitSize J.card d) (p : Point r s b)
    (m : B ∈ r.onPlane b) (nb : B ≠ 0) (two : r.I.card = 2)
    (live : Disjoint r.I J) (small : rk (whole r.F J) ≤ 4) :
    d ≤ rk (sector r J b B) := by
  let A := (whole r.F J).prod (whole r.F r.I)
  have cap : rk A ≤ 6 := by
    have z : rk (whole r.F r.I) ≤ 2 := (LinearMap.range _).finrank_le.trans
      (by rw [finrank_pi,Fintype.card_coe,two])
    exact (rk_prod _ _).trans (Nat.add_le_add small z)
  have sub : LinearMap.ker A ≤ freeInputs r.F (r.I ∪ J) := by
    intro M h i hi
    rcases Finset.mem_union.mp hi with a|a
    · exact congrFun (congrArg Prod.snd (LinearMap.mem_ker.mp h)) ⟨i,a⟩
    exact congrFun (congrArg Prod.fst (LinearMap.mem_ker.mp h)) ⟨i,a⟩
  have bound : 10 ≤ finrank ℂ (LinearMap.ker A) := by
    have k := A.finrank_range_add_finrank_ker
    rw [dimM] at k
    unfold rk at cap
    omega
  have limit := right_shelf (bound.trans (Submodule.finrank_mono sub))
  rw [Finset.card_union_of_disjoint live,two] at limit
  let D := LinearMap.ker (sector r J b B)
  have e : rk (sector r J b B) + finrank ℂ D = 6 :=
    (sector r J b B).finrank_range_add_finrank_ker.trans dimT
  have l := p.squeeze m nb (r.I ∪ J) (D := D) (by
    intro x hx i hi
    rcases Finset.mem_union.mp hi with a|a
    · rw [shot_apply,send_apply,r.panel_off p.g _ _ _ (r.silent _ a),zero_mul]
    exact congrFun (LinearMap.mem_ker.mp hx) ⟨i,a⟩)
  have cost := blends_size D
  have q : 2 + J.card + finrank ℂ (blends D) ≤ 26 :=
    (Nat.add_le_add_left l _).trans ((Nat.add_assoc _ _ _).ge.trans (Nat.add_le_add_right limit _))
  by_contra! low
  have h : 4 ≤ finrank ℂ D := by rcases count with h|h <;> omega
  have k : finrank ℂ D ≤ 6 := by omega
  interval_cases t : finrank ℂ D <;> rcases count with h|h <;> omega

end Rank41.Extra

#print axioms Rank41.Extra.space_cost
