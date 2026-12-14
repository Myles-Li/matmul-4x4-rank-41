import DoubleRows

/-! # Recursive matching and simultaneous contraction -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r}


variable {X : Type} [AddCommMonoid X] [Module ℂ X]

abbrev Twins (X : Type) [AddCommMonoid X] [Module ℂ X] :=
  (V →ₗ[ℂ] X) × (V →ₗ[ℂ] X)

def both (X : Type) [AddCommMonoid X] [Module ℂ X] (a : V) :
    Twins X →ₗ[ℂ] X × X := (LinearMap.applyₗ a).prodMap (LinearMap.applyₗ a)

def matchIn (S : Submodule ℂ (V →ₗ[ℂ] X)) (C : Submodule ℂ (X × X)) :=
  S.prod S ⊓ ⨅ a, C.comap (both X a)

theorem match_iff {S : Submodule ℂ (V →ₗ[ℂ] X)} {C : Submodule ℂ (X × X)}
    {p : Twins X} : p ∈ matchIn S C ↔
    (p.1 ∈ S ∧ p.2 ∈ S) ∧ ∀ a, (p.1 a,p.2 a) ∈ C := by
  simp only [matchIn,Submodule.mem_inf,Submodule.mem_prod,Submodule.mem_iInf,
    Submodule.mem_comap];rfl

abbrev centered (S : Submodule ℂ (Twins X)) (y : V) := S ⊓ LinearMap.ker (both X y)

theorem match_bound [Module.Finite ℂ X] {S : Submodule ℂ (V →ₗ[ℂ] X)}
    {C : Submodule ℂ (X × X)} (y : V) :
    finrank ℂ (matchIn S C) ≤ finrank ℂ C + finrank ℂ (centered (matchIn S C) y) := by
  let _ := Module.addCommMonoidToAddCommGroup ℂ (M := X)
  have q : (matchIn S C).map (both X y) ≤ C := by
    rintro _ ⟨u,h,rfl⟩
    exact (match_iff.mp h).2 y
  rw [← balance (matchIn S C) (both X y)]
  exact Nat.add_le_add_right (Submodule.finrank_mono q) _

namespace Chart
variable (d : Chart t)

abbrev secondMatch := matchIn t.pool d.firstMatch
abbrev thirdMatch := matchIn (third t) d.secondMatch
abbrev fourthMatch := matchIn (fourth t) d.thirdMatch
abbrev fifthMatch := matchIn (fifth t) d.fourthMatch

theorem step_match {u v : r.pairSpace}
    (m : (t.field u,t.field v) ∈ d.secondMatch) : (u,v) ∈ d.stepSpace := by
  apply d.step_iff.mpr
  intro a
  have p := (match_iff.mp m).2 a
  exact p.2

end Chart

end Rank41.Ten

#print axioms Rank41.Ten.match_bound
#print axioms Rank41.Ten.Chart.step_match
