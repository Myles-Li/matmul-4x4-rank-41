import ExtnNearbyRoots

/-! # Moving the radial plane gives infinitely many full roots -/

noncomputable section
namespace Rank41.Extn
open Module Matrix Rank41.Incidence

open Radial Motion Pencil Filter Topology
variable {n : ℕ} {r : Radial n} {b : V}


theorem unshared_zero (a : Good r b) {v w : Witness r b}
    (g : EligibleRoot w) (h : v.rayOf ≠ w.rayOf) {i : Fin n} (hi : i ∈ visible (r.thin b))
    (x : v.u i = 0) (y : w.u i = 0) : False := by
  have k := ((LinearMap.range (pulse r b w.u)).finrank_add_le_finrank_add_finrank
    (LinearMap.range (pulse r b v.u))).trans (Nat.add_le_add w.small v.small)
  obtain ⟨l,_⟩ := a.cover_raw (Witness.free' a h) g k
  obtain ⟨z,hz,nz⟩ := hi
  obtain ⟨_,⟨p,rfl⟩,_,⟨q,rfl⟩,rfl⟩ := Submodule.mem_sup.mp (l hz)
  exact nz (by rw [Pi.add_apply,diagonal_apply,diagonal_apply,x,y,zero_mul,zero_mul,add_zero])

theorem exclude_moving (a : Good r b) (p : Flexible r b) (f : Four r b)
    (d : ∀ᶠ t in 𝓝[≠] (0:ℂ), 2 ≤ finrank ℂ (moving r b t)) : False := by
  let bad (i : Fin n) : Set (Submodule ℂ Form) :=
    {D | ∃ v : Witness r b, EligibleRoot v ∧ i ∈ visible (r.thin b) ∧ v.u i = 0 ∧ v.rayOf = D}
  have fin (i : Fin n) : (bad i).Finite := by
    apply Set.Subsingleton.finite
    rintro _ ⟨v,_,h,x,rfl⟩ _ ⟨w,g,_,y,rfl⟩
    exact Classical.byContradiction fun e => unshared_zero a g e h x y
  apply no_many a p
  intro S hS
  let H := S ∪ ⋃ i, bad i
  have hH : H.Finite := hS.union (Set.finite_iUnion fin)
  let _ : Finite H := hH
  have avoid := eventually_all.mpr (fun i : H => f.avoids a i.val)
  obtain ⟨t,⟨k,e⟩,m⟩ := (((root_near a p).and d).and
    (avoid.filter_mono (nhdsNE_le_cofinite 0))).exists
  obtain ⟨v,h,z⟩ := k e
  have n : v.rayOf ∉ H := fun i => m ⟨_,i⟩ v z rfl
  refine ⟨v,fun i hi y => n (.inr (Set.mem_iUnion.mpr ⟨i,v,h,hi,y,rfl⟩)),fun i => n (.inl i)⟩

end Rank41.Extn

#print axioms Rank41.Extn.exclude_moving
