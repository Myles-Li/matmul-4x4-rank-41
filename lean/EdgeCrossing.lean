import RootWall

/-! # A zero projection at a simple root leaves only the paired row subspace -/

noncomputable section
namespace Rank41.Radial
open Module Matrix Rank41.Incidence
variable {n : ℕ} (r : Radial n)

open Restriction Pencil


variable {K : End ℂ V} {v w : V} {c : ℂ}

theorem in_edges (k : r.RowAction K) (d : finrank ℂ r.J ≤ finrank ℂ r.E + 2)
    (a : 3 ≤ rk (r.onTest v)) (v0 : K v = c • v)
    {M : r.J} (z : r.onTest v M = 0) : M ∈ LinearMap.range r.edges := by
  let U := LinearMap.ker (r.onRow v)
  let L := r.edges.domRestrict U
  have l : LinearMap.range L ≤ LinearMap.ker (r.onTest v) := by
    rintro _ ⟨w,rfl⟩
    change r.onTest v (r.edges w.val) = 0
    rw [r.root_test k v0,show r.onRow v w.val = 0 from w.property,zero_smul]
  have inj : Function.Injective L := fun _ _ e =>
    Subtype.ext (r.edge_inj (congrArg Subtype.val e))
  have b := (r.onRow v).finrank_range_add_finrank_ker
  have t := (Submodule.finrank_le (LinearMap.range (r.onRow v))).trans (finrank_self ℂ).le
  have m := (r.onTest v).finrank_range_add_finrank_ker
  have h := Submodule.eq_of_le_of_finrank_le l (by
    rw [LinearMap.finrank_range_of_inj inj]
    unfold U
    unfold rk at a
    omega)
  obtain ⟨u,e⟩ := h.ge (show M ∈ LinearMap.ker (r.onTest v) from z)
  exact ⟨u.val,e⟩

theorem crossing (g : r.Covered) (f : r.H = ⊤) (k : r.RowAction K)
    (d : finrank ℂ r.J ≤ finrank ℂ r.E + 2) (a : 3 ≤ rk (r.onTest v))
    (v0 : K v = c • v) {t : ℂ} (w0 : K w = t • w) (ct : c ≠ t)
    {i} (hi : i ∉ r.I) (e : r.ratio i = c) :
    r.F.output i *ᵥ w ∈ ray (r.theta t) := by
  obtain ⟨M,m,b⟩ := r.action_error g f k hi
  have u : r.onTest v ⟨M,m⟩ = 0 := by
    change M *ᵥ v = 0
    rw [b,v0,mulVec_smul,e,sub_self]
  obtain ⟨x,h⟩ := r.in_edges k d a v0 u
  have q := r.root_test k w0 x
  rw [h] at q
  change M *ᵥ w = _ at q
  rw [b,w0,mulVec_smul,e,← sub_smul] at q
  exact ((ray (r.theta t)).smul_mem_iff (sub_ne_zero.mpr ct)).mp
    (Submodule.mem_span_singleton.mpr ⟨_,q.symm⟩)

theorem supported_eigen (g : r.Covered) (f : r.H = ⊤) (k : r.RowAction K)
    {C : Mat4} (m : C ∈ r.nodes c) (u : V) : K (vecMul u C) = c • vecMul u C := by
  rw [← sub_eq_zero]
  apply dot_tests
  intro z
  obtain ⟨b,e⟩ := (r.H_mem z).mp (by rw [f]; trivial)
  have h := r.kill_diff g m e
  rw [dotProduct_sub,← k _ _ e,dotProduct_smul,dotProduct_comm b,dotProduct_comm z,
    ← dotProduct_smul,← dotProduct_sub,← dotProduct_mulVec,h,dotProduct_zero]

end Rank41.Radial

#print axioms Rank41.Radial.crossing
#print axioms Rank41.Radial.supported_eigen
