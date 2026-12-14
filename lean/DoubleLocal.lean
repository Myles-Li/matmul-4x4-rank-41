import DoubleLine

/-! # The second space of paired evaluations -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r}


namespace Chart
variable (d : Chart t)

def stepSpace := ⨅ a, d.one.comap ((t.A a).prodMap (t.A a))

theorem step_iff {u : r.pairSpace × r.pairSpace} :
    u ∈ d.stepSpace ↔ ∀ a, (t.A a u.1,t.A a u.2) ∈ d.one := by
  simp only [stepSpace,Submodule.mem_iInf,Submodule.mem_comap,LinearMap.prodMap_apply]

theorem step_le : d.stepSpace ≤ d.one := by
  intro u h
  simpa only [t.normalized] using d.step_iff.mp h t.b

theorem along_one (s : Two) (x : r.pairSpace) :
    along r.pairSpace s x ∈ d.one ↔
      x ∈ inner t (LinearMap.ker ((d.mix s).comp t.res)) := by
  change (s.1 • x,s.2 • x) ∈ d.one ↔ _
  rw [d.one_iff,inner_iff]
  simp only [map_smul,LinearMap.mem_ker,LinearMap.comp_apply,mix,LinearMap.add_apply,
    LinearMap.smul_apply]

theorem along_step (s : Two) (x : r.pairSpace) :
    along r.pairSpace s x ∈ d.stepSpace ↔
      x ∈ inner t (inner t (LinearMap.ker ((d.mix s).comp t.res))) := by
  rw [d.step_iff,inner_iff]
  apply forall_congr'
  intro a
  rw [← d.along_one]
  change (t.A a (s.1 • x),t.A a (s.2 • x)) ∈ d.one ↔
    (s.1 • t.A a x,s.2 • t.A a x) ∈ d.one
  rw [map_smul,map_smul]

theorem step_kernel {s : Two} (n : s ≠ 0) :
    finrank ℂ (d.stepSpace ⊓ LinearMap.ker (away r.pairSpace s) :
      Submodule ℂ (r.pairSpace × r.pairSpace)) ≤ 1 := by
  let P := inner t (inner t (LinearMap.ker ((d.mix s).comp t.res)))
  rw [away_ker n]
  have l : d.stepSpace ⊓ LinearMap.range (along r.pairSpace s) ≤
      P.map (along r.pairSpace s) := by
    rintro _ ⟨h,x,rfl⟩
    exact ⟨_,(d.along_step _ _).mp h,rfl⟩
  exact (Submodule.finrank_mono l).trans
    ((Submodule.finrank_map_le _ _).trans (d.twice_bound (d.mix_active n)))

theorem step_input {s : Two} {x : r.pairSpace}
    (p : along r.pairSpace s x ∈ d.stepSpace) (a : V) :
    along r.pairSpace s (t.A a x) ∈ d.one :=
  (d.along_one _ _).mpr (inner_iff.mp ((d.along_step _ _).mp p) a)

end Chart

end Rank41.Ten

#print axioms Rank41.Ten.Chart.step_kernel
#print axioms Rank41.Ten.Chart.step_input
