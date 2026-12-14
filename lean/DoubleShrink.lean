import DoubleInvariant

/-! # A two-step annihilator has dimension at most one -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r}


def inner (t : Twv.Frame r) (U : Submodule ℂ r.pairSpace) :=
  ⨅ c, U.comap (t.A c)

theorem inner_iff {U : Submodule ℂ r.pairSpace} {x : r.pairSpace} :
    x ∈ inner t U ↔ ∀ c, t.A c x ∈ U := by
  simp only [inner,Submodule.mem_iInf,Submodule.mem_comap]

theorem inner_le (t : Twv.Frame r) (U : Submodule ℂ r.pairSpace) : inner t U ≤ U := by
  intro x h
  simpa only [t.normalized] using (inner_iff.mp h t.b)

namespace System
variable (g : System t)
include g

theorem shrink {U : Submodule ℂ r.pairSpace} (h : U ≠ ⊤) {n : ℕ}
    (l : finrank ℂ U ≤ n+1) : finrank ℂ (inner t U) ≤ n := by
  by_cases a : inner t U = U
  · by_cases z : U = ⊥
    · rw [a,z,finrank_bot];exact Nat.zero_le _
    exact (h (g.irreducible (fun c _ k => inner_iff.mp (a.ge k) c) z)).elim
  exact Nat.le_of_lt_succ (lt_of_lt_of_le
    (Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (inner_le t U) a)) l)

theorem twice_bound {f : TestForm} (a : Audible t f) :
    finrank ℂ (inner t (inner t (LinearMap.ker (f.comp t.res)))) ≤ 1 := by
  let U := LinearMap.ker (f.comp t.res)
  have n : U ≠ ⊤ := by
    obtain ⟨w,m,h⟩ := a
    obtain ⟨u,rfl⟩ := t.live_le m
    exact fun k => h (show u ∈ U from k.ge Submodule.mem_top)
  have d : finrank ℂ U ≤ 3 := by
    have l := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr n)
    rw [finrank_top,g.dim] at l
    exact Nat.le_of_lt_succ l
  exact g.shrink (fun z => n (top_unique (z.ge.trans (inner_le t U)))) (g.shrink n d)

end System

end Rank41.Ten

#print axioms Rank41.Ten.System.shrink
#print axioms Rank41.Ten.System.twice_bound
