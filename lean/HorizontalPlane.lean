import HorizontalPencil

/-! # Realizing the exceptional projection on two-plane sections -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r} {d : Chart t}
open CoefficientRankSum RectangularCompletion


open Horizontal
namespace Chart
variable {Z : Tensor 40} {a b : V}

theorem shape_zero (h : Z ∈ cut t d.j) (a : V) :
    shape 40 d.f Z a = 0 ↔ Z a = 0 := by
  have k := cut_at h a
  rw [shape_eq]
  exact ⟨fun q => d.joint_faith d.joint k.1 q k.2,fun q => by rw [q,map_zero]⟩

theorem shape_plane {z : TenSpace} (h : d.term z ∈ cut t d.j) :
    LinearMap.range (shape 40 d.f (d.term z)) = d.plane z := by
  let C := shape 40 d.f (d.term z)
  have s := symmetric d.f ((t.pool_iff _).mp h.1).1
  have e : LinearMap.ker C = LinearMap.ker (d.family z) := by
    ext a
    rw [LinearMap.mem_ker,LinearMap.mem_ker,show C = shape 40 d.f (d.term z) from rfl,shape_zero h,← d.row_family]
    exact ⟨fun q => d.row_inj (q.trans (map_zero _).symm),fun q => by rw [q,map_zero]⟩
  rw [plane,← e]
  change LinearMap.range C = _
  apply Submodule.eq_of_le_of_finrank_le
  · rintro _ ⟨a,rfl⟩
    refine ann_iff.mpr fun b l => ?_
    rw [dotProduct_comm,show b ⬝ᵥ C a = a ⬝ᵥ C b from s b a,
      LinearMap.mem_ker.mp l,dotProduct_zero]
  have k := C.finrank_range_add_finrank_ker
  rw [dimV] at k
  have v := ann_dim (LinearMap.ker C)
  omega

theorem scalars (g : d.Jump) (b : V) : ∃ Z ∈ cut t d.j, Z ≠ 0 ∧ Z b = 0 := by
  let _ := tensor_finite (n := 40)
  let _ := finite_part (muted t d.j)
  have l : (cut t d.j).map (LinearMap.applyₗ b) ≤ muted t d.j := by
    rintro _ ⟨T,k,rfl⟩
    exact cut_at k _
  have n : cut t d.j ⊓ LinearMap.ker (LinearMap.applyₗ b) ≠ ⊥ := by
    intro h
    have u := (Submodule.finrank_mono l).trans g.dim.le
    have a := Twv.balance (cut t d.j) (LinearMap.applyₗ b)
    rw [g.count.1,h,finrank_bot] at a
    omega
  obtain ⟨Z,k,e⟩ := Submodule.exists_mem_ne_zero_of_ne_bot n
  exact ⟨Z,k.1,e,k.2⟩

end Chart

end Rank41.Ten

#print axioms Rank41.Ten.Chart.shape_plane
#print axioms Rank41.Ten.Chart.scalars
