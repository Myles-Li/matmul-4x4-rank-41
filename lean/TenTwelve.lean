import TenIndependent

/-! # A lower bound from the degree-five equations -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r}


namespace Equations
variable (e : Equations)

instance source_finite (n : ℕ) : Module.Finite ℂ (sources n) :=
  Module.Finite.equiv (pairEquiv (binary (n+1)) (binary n)).symm

theorem source_dim (n : ℕ) : finrank ℂ (sources n) =
    2 * (4 + (n+1) - 1).choose (n+1) + 2 * (4 + n - 1).choose n := by
  rw [sources,(pairEquiv _ _).finrank_eq,finrank_prod,dim_binary,dim_binary]

def generators (n : ℕ) : sources n →ₗ[ℂ] binary (n + 2) :=
  (e.applyFour.comp (sources n).subtype).codRestrict _ fun w => e.four_mem w.property

def dependencies : sources 0 →ₗ[ℂ] sources 3 :=
  (e.relations.comp (sources 0).subtype).codRestrict _ fun w => e.relations_mem w.property

def solutions (n : ℕ) := (LinearMap.range (e.generators n)).dualAnnihilator

theorem sol_iff {n : ℕ} (w : Module.Dual ℂ (binary (n + 2))) :
    w ∈ e.solutions n ↔ ∀ a, w (e.generators n a) = 0 := by
  rw [solutions,Submodule.mem_dualAnnihilator]
  constructor
  · exact fun h a => h _ ⟨a,rfl⟩
  rintro h _ ⟨a,rfl⟩
  exact h a

theorem ten_relations (d : e.Good) : 10 ≤ finrank ℂ (LinearMap.ker (e.generators 3)) := by
  have i : Function.Injective e.dependencies := by
    apply (injective_iff_map_eq_zero _).mpr
    intro w h
    exact Subtype.ext (e.relations_inj d w.property (congrArg Subtype.val h))
  have h : LinearMap.range e.dependencies ≤ LinearMap.ker (e.generators 3) := by
    rintro _ ⟨w,rfl⟩
    exact Subtype.ext (e.relations_zero w.val)
  apply le_trans _ (Submodule.finrank_mono h)
  rw [LinearMap.finrank_range_of_inj i,source_dim]
  decide

theorem twelve (d : e.Good) : 12 ≤ finrank ℂ (e.solutions 3) := by
  have h := (e.generators 3).finrank_range_add_finrank_ker
  have k := Subspace.finrank_add_finrank_dualAnnihilator_eq (LinearMap.range (e.generators 3))
  rw [source_dim] at h
  rw [dim_binary] at k
  change _ + _ = 110 at h
  change _ + _ = 112 at k
  have l := e.ten_relations d
  unfold solutions
  omega

end Equations

end Rank41.Ten

#print axioms Rank41.Ten.Equations.sol_iff
#print axioms Rank41.Ten.Equations.twelve
