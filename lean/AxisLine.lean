import MixedBarrier

/-! # Elementary geometry of the pencil images -/

noncomputable section
namespace Rank41.Radial
open Module Matrix Rank41.Incidence
variable {n : ℕ} (r : Radial n)

open Restriction Pencil

open Filter Topology
open scoped Matrix.Norms.Elementwise


abbrev axisPlane := ray (entries r.A *ᵥ r.y) ⊔ ray (entries r.N *ᵥ r.y)

theorem in_axes (t : ℂ) : r.axis t ∈ r.axisPlane :=
  r.axisPlane.add_mem (Submodule.mem_sup_left (in_ray _))
    (r.axisPlane.smul_mem t (Submodule.mem_sup_right (in_ray _)))

theorem axis_d (t : ℂ) : r.d ⬝ᵥ r.axis t = 1 := by
  rw [axis_dot,show r.obs r.d = 1 from r.g.ad,show r.obsN r.d = 0 from r.g.nd,
    mul_zero,add_zero]

theorem axis_e (t : ℂ) : r.e ⬝ᵥ r.axis t = t := by
  rw [axis_dot,show r.obs r.e = 0 from r.g.ae,show r.obsN r.e = 1 from r.g.ne,
    mul_one,zero_add]

theorem axis_independent {a b : ℂ} (ne : b ≠ a) : r.axis b ∉ ray (r.axis a) := by
  intro p
  obtain ⟨c,e⟩ := Submodule.mem_span_singleton.mp p
  have q := congrArg (fun z => r.d ⬝ᵥ z) e
  simp only [dotProduct_smul,axis_d,smul_eq_mul,mul_one] at q
  rw [q,one_smul] at e
  exact ne (by rw [← r.axis_e b,← e,axis_e])

theorem axes_generated {a b : ℂ} (ne : b ≠ a) {D : Submodule ℂ V} (h : r.axis a ∈ D)
    (k : r.axis b ∈ D) : r.axisPlane ≤ D := by
  have v : entries r.N *ᵥ r.y ∈ D := by
    have u := D.sub_mem k h
    rwa [axis,axis,add_sub_add_left_eq_sub,← sub_smul,D.smul_mem_iff (sub_ne_zero.mpr ne)] at u
  have w : entries r.A *ᵥ r.y ∈ D := (D.add_mem_iff_left (D.smul_mem a v)).mp h
  exact sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr w)
    ((Submodule.span_singleton_le_iff_mem _ _).mpr v)

theorem axes_dim : finrank ℂ r.axisPlane = 2 := by
  have nz := r.axis_ne 0
  have f : ray (r.axis 0) < r.axisPlane :=
    lt_of_le_of_ne ((Submodule.span_singleton_le_iff_mem _ _).mpr (r.in_axes _))
      (fun e => r.axis_independent one_ne_zero (e.ge (r.in_axes _)))
  have l := Submodule.finrank_lt_finrank_of_lt f
  rw [show finrank ℂ (ray (r.axis 0)) = 1 from finrank_span_singleton nz] at l
  exact le_antisymm (dim_plane _ _) l

theorem axes_off : r.axisPlane ≤ perp r.x := by
  apply r.axes_generated one_ne_zero
  all_goals
    change r.x ⬝ᵥ r.axis _ = 0
    rw [axis_dot,obs_x,obsN_x,mul_zero,add_zero]

theorem escape_axis {D : Submodule ℂ V} (h : ¬ r.axisPlane ≤ D) :
    ∀ᶠ t : ℂ in cofinite, r.axis t ∉ D := by
  by_cases e : ∃ t, r.axis t ∈ D
  · obtain ⟨t,ht⟩ := e
    filter_upwards [eventually_cofinite_ne t] with a ne using
      fun f => h (r.axes_generated ne ht f)
  exact Eventually.of_forall (not_exists.mp e)

theorem axis_choice {D : Submodule ℂ V} (h : ¬ r.axisPlane ≤ D) :
    ∃ a b, b ≠ a ∧ r.axis a ∉ D ∧ r.axis b ∉ D := by
  obtain ⟨a,m⟩ := (r.escape_axis h).exists
  obtain ⟨b,n,k⟩ := ((r.escape_axis h).and (eventually_cofinite_ne a)).exists
  exact ⟨a,b,k,m,n⟩

theorem axes_open {z : V} (h : z ∈ r.axisPlane) (ne : r.d ⬝ᵥ z ≠ 0) :
    ∃ t, r.axis t ∈ ray z := by
  obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp h
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hx
  obtain ⟨k,rfl⟩ := Submodule.mem_span_singleton.mp hy
  have d : c ≠ 0 := by
    rw [dotProduct_add,dotProduct_smul,dotProduct_smul,← read_outer,← read_outer,
      r.g.ad,r.g.nd,smul_zero,add_zero,smul_eq_mul,mul_one] at ne
    exact ne
  exact ⟨c⁻¹*k,Submodule.mem_span_singleton.mpr ⟨c⁻¹,by
    rw [smul_add,inv_smul_smul₀ d,smul_smul,axis]⟩⟩

end Rank41.Radial

#print axioms Rank41.Radial.axes_dim
#print axioms Rank41.Radial.axis_choice
#print axioms Rank41.Radial.axes_open
