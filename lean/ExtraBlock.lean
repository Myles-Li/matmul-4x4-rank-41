import ExtraSignals

/-! # A bound on the output defect by transposition -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter

open Poles
variable {r : Radial 40} {s : Split r} {b : V} {B : r.pairSpace} {J : Finset (Fin 40)}


open scoped Classical
namespace Split
variable (s)

def block := Finset.univ.filter fun i => s.k i ≠ 0

theorem in_block (i : Fin 40) : i ∈ s.block ↔ s.k i ≠ 0 := by simp [block]

theorem active_block : Disjoint r.I s.block := by
  apply Finset.disjoint_left.mpr
  exact fun i h m => (s.in_block i).mp m (((r.memS _).mp s.mem.1).2 _ h)

theorem clear (h : s.Ready) (c : s.Circuit) (g : r.Covered) :
    s.block.card + finrank ℂ (outKer r.F (r.I ∪ s.block)) + r.I.card ≤ 25 := by
  have u := s.four h c
  let L := s.signals.prod (r.A.prod r.N)
  have low : 10 ≤ finrank ℂ (LinearMap.ker L) := by
    have q : rk (r.A.prod r.N) ≤ 2 := (LinearMap.range _).finrank_le.trans
      (by rw [finrank_prod,finrank_self])
    have j : rk L ≤ 6 := (rk_prod _ _).trans (Nat.add_le_add u q)
    have m := L.finrank_range_add_finrank_ker
    rw [dimM] at m
    unfold rk at j
    omega
  have k : LinearMap.ker L ≤ untouched r (r.I ∪ s.block) := by
    intro M m
    have a : s.signals M = 0 := congrArg Prod.fst (LinearMap.mem_ker.mp m)
    have e : r.A M = 0 := congrArg (fun p => p.2.1) (LinearMap.mem_ker.mp m)
    have f : r.N M = 0 := congrArg (fun p => p.2.2) (LinearMap.mem_ker.mp m)
    apply LinearMap.mem_ker.mpr
    funext i
    change r.F.left i M = 0
    rcases Finset.mem_union.mp i.property with w|w
    · exact g _ e f _ (r.silent _ w)
    change r.scale (r.adjust M) s.k = 0 at a
    rw [adjust_eq,e,f,zero_smul,zero_smul,sub_zero,sub_zero] at a
    have z := congrFun a i.val
    rw [scale_apply,Pi.zero_apply] at z
    exact (div_eq_zero_iff.mp ((mul_eq_zero.mp z).resolve_right ((s.in_block _).mp w))).resolve_right
      (r.active_nonzero _ (Finset.disjoint_right.mp s.active_block w))
  have t := left_shelf (low.trans (Submodule.finrank_mono k))
  rw [Finset.card_union_of_disjoint s.active_block] at t
  rwa [add_comm _ r.I.card,← add_assoc]

end Split

end Rank41.Extra

#print axioms Rank41.Extra.Split.clear
