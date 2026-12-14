import HorizontalSelect

/-! # Surjective row restrictions on a moving plane -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r} {d : Chart t}
open CoefficientRankSum RectangularCompletion


open Horizontal

structure Panel (d : Chart t) (Z : Tensor 40) : Prop where
  scalar : Z ∈ cut t d.j
  width : finrank ℂ (LinearMap.range Z) = 2
  enough : finrank ℂ (zeroRows r Z) ≤ 6

theorem range_scalar {Z : Tensor 40} (h : Z ∈ cut t d.j) :
    LinearMap.range Z ≤ muted t d.j := by
  rintro _ ⟨a,rfl⟩
  exact cut_at h _

theorem scalar_rank {Z : Tensor 40} (k : Z ∈ cut t d.j) :
    finrank ℂ (LinearMap.range Z) = finrank ℂ (LinearMap.range (shape 40 d.f Z)) := by
  have h : LinearMap.ker (shape 40 d.f Z) = LinearMap.ker Z := by
    ext a
    rw [LinearMap.mem_ker,LinearMap.mem_ker,Chart.shape_zero k]
  let _ := Module.addCommMonoidToAddCommGroup ℂ (M := Datum 40)
  have a := (shape 40 d.f Z).finrank_range_add_finrank_ker
  rw [h] at a
  exact Nat.add_right_cancel (Z.finrank_range_add_finrank_ker.trans a.symm)

theorem Chart.Jump.panel (k : d.Jump) {E : Submodule ℂ V} (e : finrank ℂ E ≤ 2) :
    ∃ Z, Panel d Z ∧ ¬LinearMap.range (shape 40 d.f Z) ≤ E := by
  obtain ⟨a,n,p⟩ := direction_normal k
  obtain ⟨b,h,m,f,l⟩ := d.select_plane (perp_dim n) e
  obtain ⟨Z,z,q,u⟩ := Chart.scalars k b
  obtain ⟨x,c⟩ := d.coefficients.surjective ⟨Z,z.1⟩
  have y : d.term x = Z := congrArg Subtype.val c
  subst Z
  have nx : x ≠ 0 := by intro y;rw [y,map_zero] at q;exact q rfl
  have i : d.plane x = Section (perp a) b := by
    apply Submodule.eq_of_le_of_finrank_le
    · intro v w
      have j := (d.plane_iff _ _).mp w
      exact ⟨(dotProduct_comm _ _).trans (j _ (on_direction p z)),
        (dotProduct_comm _ _).trans (j _ u)⟩
    have o := h.local_rank x (d.row_inj (by rw [d.row_family,u,map_zero])) nx
    have g := (d.family x).finrank_range_add_finrank_ker
    rw [dimV] at g
    have w := ann_dim (LinearMap.ker (d.family x))
    unfold rk at o
    unfold plane
    omega
  rw [← i] at m f l
  refine ⟨_,⟨z,by rw [scalar_rank z,shape_plane z,m],?_⟩,by rw [shape_plane z];exact l⟩
  have s : (zeroRows r (d.term x)).map (firstSlot r).subtype ≤ cuts r (d.plane x) := by
    rintro _ ⟨M,j,rfl⟩
    exact ⟨vanishOn_iff.mpr (d.annihilates.mp (zeroRows_iff.mp j)),M.property⟩
  have w := (Submodule.finrank_mono s).trans f
  rwa [Submodule.finrank_map_subtype_eq] at w

end Rank41.Ten

#print axioms Rank41.Ten.Chart.Jump.panel
