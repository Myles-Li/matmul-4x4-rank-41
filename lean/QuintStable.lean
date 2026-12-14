import QuintOutput

/-! # A stable test space of dimension at least five -/

noncomputable section
namespace Rank41.Radial.Quint
open Module Matrix Rank41.Incidence Restriction Pencil
open CoefficientRankSum RectangularCompletion

variable {r s : Radial 40}

open Twv


namespace Case
variable (a : Case r s)
include a

theorem absent (o : Outside (outputWalls r.F) r.y) (d : 7 ≤ finrank ℂ (envelope r))
    {C : Mat4} (m : C ∈ r.secondPanel) : ¬ Total r C := by
  intro t
  have eq := Submodule.eq_of_le_of_finrank_le (a.upper m) (a.invisible_dim.trans (a.lower t d))
  have h : SeesAll r C := by
    intro i n z
    obtain ⟨v,p,q,j⟩ := outside_output o a.broad i
    apply j
    apply dot_tests
    intro b
    obtain ⟨x,k⟩ := eq.ge (invisible_test p q b)
    have g : weight r C i * shift r x i =
        r.F.left i r.X * pairing (r.F.output i) (vecMulVec v b) := congrFun k i
    rw [z,zero_mul,pairing_outer,dotProduct_mulVec] at g
    rw [dotProduct_comm]
    exact (mul_eq_zero.mp g.symm).resolve_left (r.active_nonzero i n)
  exact (by decide : ¬27 ≤ 26) ((a.higher t d h).trans
    ((Submodule.finrank_mono (a.upper m)).trans a.invisible_dim))

theorem stable (o : Outside (outputWalls r.F) r.y) :
    ∀ C ∈ r.secondPanel, r.nextTest C ∈ r.secondPanel := by
  by_cases d : 7 ≤ finrank ℂ (envelope r)
  · let f := (LinearMap.pi fun i => pairing (r.F.output i)).domRestrict r.secondPanel
    obtain ⟨C,h⟩ := max_coordinate f
    have t := a.absent o d C.property
    unfold Total at t
    push Not at t
    obtain ⟨i,n,z,B,b,v⟩ := t
    let K := r.firstPanel ⊓ LinearMap.ker (pairing (r.F.output i))
    have u : r.secondPanel ≤ K := fun M m => ⟨m.1,h i z ⟨M,m⟩⟩
    have k : K < r.firstPanel := lt_of_le_of_ne inf_le_left
      (fun g => v (show B ∈ K from g.ge b).2)
    have l := Submodule.finrank_lt_finrank_of_lt k
    rw [a.counts.2.2.2.2] at l
    have j := Submodule.eq_of_le_of_finrank_le u ((Nat.le_of_lt_succ l).trans a.second)
    intro M m
    apply j.ge
    refine ⟨m.2,LinearMap.mem_ker.mpr ?_⟩
    rw [r.test_ratio m.1 n,show pairing (r.F.output i) M = 0 from (u m).2,mul_zero]
  have u : envelope r = r.firstPanel := by
    symm
    apply Submodule.eq_of_le_of_finrank_le le_sup_left
    rw [a.counts.2.2.2.2]
    omega
  intro C m
  exact ⟨m.2,u.le (Submodule.mem_sup_right
    (show r.nextTest (r.nextTest C) ∈ r.firstPanel.map r.nextTest from ⟨_,m.2,rfl⟩))⟩

end Case

end Rank41.Radial.Quint

#print axioms Rank41.Radial.Quint.Case.absent
#print axioms Rank41.Radial.Quint.Case.stable
