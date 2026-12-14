import NodePlane

/-! # Output directions at a root of the row operator -/

noncomputable section
namespace Rank41.Radial
open Module Matrix Rank41.Incidence
variable {n : ℕ} (r : Radial n)

open Restriction Pencil


variable {K : End ℂ V} {v w : V} {c : ℂ}

theorem off_root (g : r.Covered) (f : r.H = ⊤) (k : r.RowAction K)
    (v0 : K v = c • v) {i} (hi : i ∉ r.groupAt c) :
    r.F.output i *ᵥ v ∈ LinearMap.range (r.onTest v) := by
  have b : i ∉ r.I := fun h => hi (r.includes_anchors _ h)
  have q : r.ratio i ≠ c := fun t => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inr t⟩)
  obtain ⟨M,m,e⟩ := r.action_error g f k b
  apply ((LinearMap.range (r.onTest v)).smul_mem_iff (sub_ne_zero.mpr q)).mp
  exact ⟨⟨M,m⟩,by change M *ᵥ v = _; rw [e,v0,mulVec_smul,sub_smul]⟩

theorem root_read (g : r.Covered) (f : r.H = ⊤) (k : r.RowAction K)
    (v0 : K v = c • v) {a} (ha : a ∈ ann (LinearMap.range (r.onTest v))) :
    vecMulVec a v ∈ r.nodes c := by
  intro i hi
  rw [pairing_outer]
  exact ann_iff.mp ha _ (r.off_root g f k v0 hi)

theorem test_three (g : r.Covered) (f : r.H = ⊤) (k : r.RowAction K)
    (p : r.ThinNodes) (v0 : K v = c • v) (nv : v ≠ 0) : 3 ≤ rk (r.onTest v) := by
  by_contra! low
  have b := ann_dim (LinearMap.range (r.onTest v))
  unfold rk at low
  obtain ⟨D,l,d⟩ := subplane (H := ann (LinearMap.range (r.onTest v))) (by omega)
  exact p _ D d v nv fun _ h => r.root_read g f k v0 (l h)

theorem action_pair (g : r.Covered) (f : r.H = ⊤) (k : r.RowAction K)
    (v0 : K v = c • v) (w0 : K w = c • w) {i} (hi : i ∉ r.groupAt c) :
    (r.F.output i *ᵥ v,r.F.output i *ᵥ w) ∈ LinearMap.range ((r.onTest v).prod (r.onTest w)) := by
  have b : i ∉ r.I := fun h => hi (r.includes_anchors _ h)
  have q : r.ratio i ≠ c := fun t => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inr t⟩)
  obtain ⟨M,m,e⟩ := r.action_error g f k b
  apply ((LinearMap.range ((r.onTest v).prod (r.onTest w))).smul_mem_iff (sub_ne_zero.mpr q)).mp
  refine ⟨⟨M,m⟩,Prod.ext ?_ ?_⟩
  · change M *ᵥ v = (r.ratio i - c) • (r.F.output i *ᵥ v)
    rw [e,v0,mulVec_smul,sub_smul]
  change M *ᵥ w = (r.ratio i - c) • (r.F.output i *ᵥ w)
  rw [e,w0,mulVec_smul,sub_smul]

theorem root_pair_limit (k : r.RowAction K) (v0 : K v = c • v) (w0 : K w = c • w) :
    rk ((r.onTest v).prod (r.onTest w)) + finrank ℂ r.E ≤ finrank ℂ r.J + 2 := by
  let L := (r.onTest v).prod (r.onTest w)
  let A := (r.onRow v).prod (r.onRow w)
  have m : rk (L.comp r.edges) ≤ rk A := by
    apply rk_mono
    intro u h
    have y : r.onRow v u = 0 := congrArg Prod.fst h
    have z : r.onRow w u = 0 := congrArg Prod.snd h
    apply Prod.ext
    · change r.onTest v (r.edges u) = 0
      rw [r.root_test k v0,y,zero_smul]
    change r.onTest w (r.edges u) = 0
    rw [r.root_test k w0,z,zero_smul]
  have t := Submodule.finrank_le (LinearMap.range A)
  rw [finrank_prod,finrank_self] at t
  exact (r.edge_rank L).trans (Nat.add_le_add le_rfl (m.trans t))

end Rank41.Radial

#print axioms Rank41.Radial.test_three
#print axioms Rank41.Radial.action_pair
#print axioms Rank41.Radial.root_pair_limit
