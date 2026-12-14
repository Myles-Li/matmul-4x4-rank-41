import TwvPool

/-! # Exact dimensions of the simultaneous coefficient and tensor spaces -/

noncomputable section
namespace Rank41.Twv
open Module Matrix Rank41.Incidence Rank41.Radial
variable {n : ℕ} {r : Radial n}


theorem mono_dim {X Y : Type} [AddCommMonoid X] [Module ℂ X] [Module.Finite ℂ X]
    [AddCommMonoid Y] [Module ℂ Y] (S : Submodule ℂ X) {f : X →ₗ[ℂ] Y}
    (inj : Function.Injective f) : finrank ℂ (S.map f) = finrank ℂ S := by
  let _ := Module.addCommMonoidToAddCommGroup ℂ (M := X)
  let _ := Module.addCommMonoidToAddCommGroup ℂ (M := Y)
  have h := balance S f
  rwa [LinearMap.ker_eq_bot.mpr inj,inf_bot_eq,finrank_bot,add_zero] at h

theorem finite_VHom {X : Type} [AddCommMonoid X] [Module ℂ X] [Module.Finite ℂ X] :
    Module.Finite ℂ (V →ₗ[ℂ] X) := by
  let _ := Module.addCommMonoidToAddCommGroup ℂ (M := X)
  infer_instance

theorem tensor_finite : Module.Finite ℂ (Tensor n) := finite_VHom (X := Datum n)

namespace Frame
variable (t : Frame r)

abbrev edge := (t.pool ⊓ LinearMap.ker (LinearMap.applyₗ r.y) : Submodule ℂ (Tensor n))

theorem slice_kernel (two : r.I.card = 2) :
    t.sliceSpace ⊓ LinearMap.ker (pulse n r.y) = t.piece.map t.base := by
  apply le_antisymm
  · intro s h
    obtain ⟨u,rfl⟩ := t.exact_base two ((t.slice_iff _).mp h.1).1 h.2
    exact ⟨u,(t.base_mem _).mp h.1,rfl⟩
  rintro _ ⟨u,p,rfl⟩
  exact ⟨(t.base_mem _).mpr p,by change pulse n r.y (t.base u) = 0; rw [pulse_base,t.read_y,map_zero]⟩

theorem dim_slice (two : r.I.card = 2) (wide : Wide r.F r.y) :
    finrank ℂ t.sliceSpace = finrank ℂ t.live + finrank ℂ t.piece := by
  have h := balance t.sliceSpace (pulse n r.y)
  rw [t.slice_live two wide,t.slice_kernel two,mono_dim _ t.base_inj] at h
  exact h.symm

theorem edge_iff (two : r.I.card = 2) (cl : t.Closed) (T : Tensor n) :
    T ∈ t.edge ↔ ∃ u ∈ t.piece, t.field u = T := by
  constructor
  · rintro ⟨h,y⟩
    obtain ⟨u,rfl⟩ := t.exact_field two ((t.pool_iff _).mp h).1 y
    exact ⟨u,(t.field_mem two cl).mp h,rfl⟩
  rintro ⟨u,h,rfl⟩
  exact ⟨(t.field_mem two cl).mpr h,t.field_y u⟩

theorem dim_edge (two : r.I.card = 2) (cl : t.Closed) :
    finrank ℂ t.edge = finrank ℂ t.piece := by
  have b : atPoint t.edge t.b = t.piece.map t.base := by
    apply le_antisymm
    · rintro _ ⟨T,h,rfl⟩
      obtain ⟨u,p,rfl⟩ := (t.edge_iff two cl _).mp h
      exact ⟨u,p,(t.field_b u).symm⟩
    rintro _ ⟨u,h,rfl⟩
    exact ⟨_,(t.edge_iff two cl _).mpr ⟨u,h,rfl⟩,t.field_b u⟩
  have z : t.edge ⊓ LinearMap.ker (LinearMap.applyₗ t.b) = ⊥ := by
    apply bot_unique
    rintro T ⟨h,hb⟩
    obtain ⟨u,_,rfl⟩ := (t.edge_iff two cl _).mp h
    have e : t.field u t.b = 0 := hb
    rw [t.field_b] at e
    have n := t.base_inj (e.trans (map_zero _).symm)
    rw [Submodule.mem_bot]
    apply LinearMap.ext
    intro c
    rw [t.field_eq,n,map_zero,map_zero]
    rfl
  unfold atPoint at b
  let _ := tensor_finite (n := n)
  have e := balance t.edge (LinearMap.applyₗ t.b)
  rw [b,mono_dim _ t.base_inj,z,finrank_bot,add_zero] at e
  exact e.symm

theorem dim_pool (two : r.I.card = 2) (wide : Wide r.F r.y) (cl : t.Closed) :
    finrank ℂ t.pool = finrank ℂ t.sliceSpace + finrank ℂ t.piece := by
  let _ := tensor_finite (n := n)
  have h := balance t.pool (LinearMap.applyₗ r.y)
  change finrank ℂ (atPoint t.pool r.y) + finrank ℂ t.edge = _ at h
  rw [t.pool_onto two wide cl,t.dim_edge two cl] at h
  exact h.symm

end Frame

end Rank41.Twv

#print axioms Rank41.Twv.Frame.dim_slice
#print axioms Rank41.Twv.Frame.edge_iff
#print axioms Rank41.Twv.Frame.dim_edge
#print axioms Rank41.Twv.Frame.dim_pool
