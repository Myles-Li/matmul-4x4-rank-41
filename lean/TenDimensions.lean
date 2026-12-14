import TenCoordinates

/-! # Two linear constraints and ten quadratic constraints -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r}


namespace Chart
variable (d : Chart t)

theorem dim_tensors : finrank ℂ d.tensors = 10 := by
  let _ := tensor_finite (n := 40)
  let L : Tensor 40 →ₗ[ℂ] V →ₗ[ℂ] FormsDual 1 := LinearMap.compRight ℂ d.code
  have k : t.pool ⊓ LinearMap.ker L = ⊥ := by
    apply bot_unique
    intro T h
    rw [Submodule.mem_bot]
    exact LinearMap.ext fun a =>
      d.code_inj (((t.pool_iff _).mp h.1).2 a) (LinearMap.congr_fun
        (show d.code.comp T = 0 from h.2) a)
  have e : d.tensors.map (down 1) = t.pool.map L := by
    apply le_antisymm
    · rintro _ ⟨w,h,rfl⟩
      exact h
    rintro _ ⟨T,h,rfl⟩
    obtain ⟨w,q⟩ := d.quadratic_of h
    exact ⟨w,(d.tensors_iff _).mpr ⟨T,h,q⟩,(LinearMap.ext q).symm⟩
  have b := balance t.pool L
  rwa [k,finrank_bot,add_zero,← e,mono_dim _ (down_inj 1),d.size] at b

abbrev lines := d.rows.dualCoannihilator

abbrev quadrics := d.tensors.dualCoannihilator

theorem dim_lines : finrank ℂ d.lines = 2 := by
  have h := Subspace.finrank_add_finrank_dualCoannihilator_eq d.rows
  rw [dim_binary,d.dim_rows] at h
  exact Nat.add_left_cancel (show 6 + finrank ℂ d.lines = 6 + 2 from h)

theorem dim_quadrics : finrank ℂ d.quadrics = 10 := by
  have h := Subspace.finrank_add_finrank_dualCoannihilator_eq d.tensors
  rw [dim_binary,d.dim_tensors] at h
  exact Nat.add_left_cancel (show 10 + finrank ℂ d.quadrics = 10 + 10 from h)

theorem tensor_row {w : FormsDual 2} (h : w ∈ d.tensors) (a : V) :
    down 1 w a ∈ d.rows := by
  obtain ⟨T,m,q⟩ := (d.tensors_iff _).mp h
  exact ⟨_,((t.pool_iff _).mp m).2 a,q a⟩

theorem multiply_line {w : binary 1} (h : w ∈ d.lines) (a : V) : up 1 a w ∈ d.quadrics := by
  apply (Submodule.mem_dualCoannihilator _).mpr
  intro v m
  exact (Submodule.mem_dualCoannihilator _).mp h _ (d.tensor_row m a)

end Chart

end Rank41.Ten

#print axioms Rank41.Ten.Chart.dim_lines
#print axioms Rank41.Ten.Chart.dim_quadrics
#print axioms Rank41.Ten.Chart.multiply_line
