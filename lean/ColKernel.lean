import ColOutput
import ExtnPeak

/-! # The first kernel of a single physical column -/

noncomputable section
namespace Rank41.Column
open Module Matrix Rank41.Incidence

open Restriction Pencil Radial

open CoefficientRankSum RectangularCompletion
open Rank41.Cub
variable {F : Square ℂ (Fin 40)} {z h : V} {s : Finset (Fin 40)} {K : Submodule ℂ Mat4}


open Twv

variable {r : Radial 40} {u : Words 40} {R : Mat4 →ₗ[ℂ] V}

abbrev reduceRow (r : Radial 40) (R : Mat4 →ₗ[ℂ] V) := R.domRestrict (firstSlot r)
abbrev column (r : Radial 40) (z : V) := (atCol z).domRestrict (firstSlot r)
abbrev silentSpace (r : Radial 40) (z : V) := LinearMap.ker (column r z)
def common (r : Radial 40) (z : V) (R : Mat4 →ₗ[ℂ] V) :=
  (LinearMap.ker ((column r z).prod (reduceRow r R))).map (firstSlot r).subtype
abbrev depth (r : Radial 40) (z : V) (R : Mat4 →ₗ[ℂ] V) :=
  finrank ℂ ((silentSpace r z).map (reduceRow r R))

def marks (r : Radial 40) (u : Words 40) :=
  Finset.univ.filter (fun i => i ∉ r.I ∧ u i ≠ 0)

structure Data (r : Radial 40) (z : V) (u : Words 40) (R : Mat4 →ₗ[ℂ] V) : Prop where
  two : r.I.card = 2
  eligible : Eligible (entries r.A) (entries r.N)
  nz : z ≠ 0
  useful : ∃ M, OpenSlot r.F r.i r.j M ∧ R M ≠ 0
  phys : ∀ M, OpenSlot r.F r.i r.j M → M *ᵥ z = 0 →
    diag r.F M u = ev r.F r.i r.j (vecMulVec z (R M))
  square : ∀ M, OpenSlot r.F r.i r.j M →
    Twv.raw r.F M (diag r.F M u) = (2 : ℂ) • vecMulVec (M *ᵥ z) (R M)

theorem marks_iff (i : Fin 40) : i ∈ marks r u ↔ i ∉ r.I ∧ u i ≠ 0 := by simp [marks]

namespace Data
variable (d : Data r z u R)
include d

theorem onto : Function.Surjective (column r z) := by
  by_contra bad
  have l : finrank ℂ (LinearMap.range (column r z)) < 4 := by
    by_contra! a
    exact bad (LinearMap.range_eq_top.mp (Submodule.eq_of_le_of_finrank_le le_top
      (by rw [finrank_top,dimV];exact a)))
  have t := ann_dim (LinearMap.range (column r z))
  obtain ⟨v,m,n⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show ann (LinearMap.range (column r z)) ≠ ⊥ by intro e;rw [e,finrank_bot] at t;omega)
  have a : vecMulVec v z ∈ orthMat (firstSlot r) := by
    apply (orthMat_iff _ _).mpr
    intro M h
    rw [pairing_swap,pairing_outer]
    exact ann_iff.mp m _ ⟨⟨M,h⟩,rfl⟩
  exact vecMulVec_ne_zero n d.nz (first_clean d.eligible a (Matrix.rank_vecMulVec_le _ _))

theorem cost : depth r z R + finrank ℂ (common r z R) = 10 := by
  have p := ((column r z).prod (reduceRow r R)).finrank_range_add_finrank_ker
  rw [first_dim] at p
  have q := Extn.projected_rank (column r z) (reduceRow r R)
  rw [rk,rk,LinearMap.range_eq_top.mpr d.onto,finrank_top,dimV] at q
  rw [common,Submodule.finrank_map_subtype_eq,depth,silentSpace]
  exact (show ∀ a b c : ℕ, a+b=14 → a=4+c → c+b=10 by intros;omega) _ _ _ p q

theorem physical {M : firstSlot r} (k : column r z M = 0) {i : Fin 40} (hi : i ∉ r.I) :
    r.F.left i M.val * u i = r.F.right i (vecMulVec z (R M.val)) := by
  have m : ¬(i = r.i ∨ i = r.j) := fun a => hi (r.ij_subset (by simpa using a))
  have h := congrFun (d.phys M.val (first_iff.mp M.property) k) i
  rwa [ev,if_neg m] at h

theorem joint_zero {M : firstSlot r} (k : column r z M = 0) (w : R M.val = 0)
    {i : Fin 40} (hi : i ∈ r.I ∪ marks r u) : r.F.left i M.val = 0 := by
  rcases Finset.mem_union.mp hi with a|a
  · obtain ⟨x,y⟩ := first_iff.mp M.property
    exact r.covers d.two M.val x y i (r.silent i a)
  obtain ⟨b,c⟩ := (marks_iff _).mp a
  have g := d.physical k b
  rw [w,vecMulVec_zero,map_zero] at g
  exact (mul_eq_zero.mp g).resolve_right c

theorem vanish (M : Mat4) (m : M ∈ common r z R) (i) (hi : i ∈ r.I ∪ marks r u) :
    r.F.left i M = 0 := by
  obtain ⟨a,h,rfl⟩ := m
  have l := LinearMap.mem_ker.mp h
  exact d.joint_zero (M := a) (congrArg Prod.fst l) (congrArg Prod.snd l) hi

theorem small : depth r z R ≤ 1 := by
  by_contra! bad
  have k : ∀ M ∈ common r z R, ∀ w ∈ (silentSpace r z).map (reduceRow r R),
      send r.F M (vecMulVec z w) = 0 := by
    rintro M m _ ⟨a,ha,rfl⟩
    funext i
    rw [send_apply,Pi.zero_apply]
    by_cases hi : i ∈ r.I ∪ marks r u
    · rw [d.vanish M m i hi,zero_mul]
    have off : i ∉ r.I := fun p => hi (Finset.mem_union_left _ p)
    have zz : u i = 0 := by_contradiction fun p => hi (Finset.mem_union_right _ ((marks_iff i).mpr ⟨off,p⟩))
    change r.F.left i M * r.F.right i (vecMulVec z (R a.val)) = 0
    rw [← d.physical (M := a) ha off,zz,mul_zero,mul_zero]
  have h := physical_rows r.correct (by simp) d.nz (H := (silentSpace r z).map (reduceRow r R)) bad k
  exact (not_lt.mpr (show 10 ≤ _ from (Nat.add_comm _ _ |>.trans d.cost).ge)) h

theorem cut : Cut r.F (common r z R) (r.I ∪ marks r u) z := by
  have a := d.cost
  have b := d.small
  refine ⟨r.correct,d.nz,(show ∀ x y : ℕ, x+y=10 → x≤1 → 9≤y by intros;omega) _ _ a b,?_,d.vanish⟩
  rintro _ ⟨m,hm,rfl⟩
  exact congrArg Prod.fst (LinearMap.mem_ker.mp hm)

theorem limits : (marks r u).card ≤ 10 ∧ (depth r z R = 0 → (marks r u).card ≤ 7) := by
  obtain ⟨a,b⟩ := input_price d.cut
  have dis : Disjoint r.I (marks r u) := Finset.disjoint_left.mpr fun i h m => (marks_iff i |>.mp m).1 h
  rw [Finset.card_union_of_disjoint dis,d.two] at a b
  have t := d.cost
  refine ⟨by omega,fun e => ?_⟩
  have j := b ((show ∀ x y : ℕ, x+y=10 → x=0 → 10≤y by intros;omega) _ _ t e)
  omega

end Data

end Rank41.Column

#print axioms Rank41.Column.Data.limits
