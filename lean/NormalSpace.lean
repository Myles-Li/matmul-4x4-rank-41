import SingularMask

/-! # Transverse directions and the unique common column -/

noncomputable section
namespace Rank41.Radial
open Module Matrix Rank41.Incidence
variable {n : ℕ} (r : Radial n)

open Motion


open Pencil
variable {y b c : V}

abbrev normalSpace (y b : V) := (ray y ⊔ ray b : Submodule ℂ V)

theorem free_row_iff : FreeRow y b ↔ b ∉ ray y := by
  constructor
  · rintro ⟨w,m,n⟩ h
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp h
    rw [smul_dotProduct,m,smul_zero] at n
    contradiction
  intro h
  obtain ⟨w,a,k⟩ := separate_vec h
  exact ⟨w,k _ (in_ray _),a⟩

theorem normal_iff : normalPair y b c ↔ c ∉ normalSpace y b := by
  constructor
  · rintro ⟨w,m,n,x⟩ h
    obtain ⟨u,p,v,q,rfl⟩ := Submodule.mem_sup.mp h
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp p
    obtain ⟨d,rfl⟩ := Submodule.mem_span_singleton.mp q
    rw [add_dotProduct,smul_dotProduct,smul_dotProduct,m,n,smul_zero,smul_zero,add_zero] at x
    contradiction
  intro h
  obtain ⟨w,a,k⟩ := separate_vec h
  exact ⟨w,k _ (Submodule.mem_sup_left (in_ray _)),k _ (Submodule.mem_sup_right (in_ray _)),a⟩

theorem dim_normalSpace (hy : y ≠ 0) (nb : FreeRow y b) : finrank ℂ (normalSpace y b) = 2 := by
  have l : ray y < normalSpace y b := lt_of_le_of_ne le_sup_left (fun e =>
    free_row_iff.mp nb ((sup_eq_left.mp e.symm) (in_ray b)))
  have h := Submodule.finrank_lt_finrank_of_lt l
  rw [show finrank ℂ (ray y) = 1 from finrank_span_singleton hy] at h
  exact le_antisymm (dim_plane _ _) h

theorem normal_triple (hy : y ≠ 0) (nb : FreeRow y b) (nc : normalPair y b c)
    (w : perp y) (nw : w ≠ 0) (bw : b ⬝ᵥ w.val = 0) (cw : c ⬝ᵥ w.val = 0) :
    normalSpace y b ⊔ ray c = perp w.val := by
  have l : normalSpace y b < normalSpace y b ⊔ ray c :=
    lt_of_le_of_ne le_sup_left (fun e => normal_iff.mp nc ((sup_eq_left.mp e.symm) (in_ray c)))
  have h := Submodule.finrank_lt_finrank_of_lt l
  rw [dim_normalSpace hy nb] at h
  have u {p : V} (a : p ⬝ᵥ w.val = 0) : ray p ≤ perp w.val := by
    apply (Submodule.span_singleton_le_iff_mem _ _).mpr
    change w.val ⬝ᵥ p = 0
    rwa [dotProduct_comm]
  exact Submodule.eq_of_le_of_finrank_le (sup_le (sup_le (u w.property) (u bw)) (u cw))
    (by rw [perp_dim (show w.val ≠ 0 from fun e => nw (Subtype.ext e))]; exact h)

theorem common_column (hy : y ≠ 0) (nb : FreeRow y b) (nc : normalPair y b c)
    {w : perp y} (nw : w ≠ 0) (bw : b ⬝ᵥ w.val = 0) (cw : c ⬝ᵥ w.val = 0)
    {z : perp y} (bz : b ⬝ᵥ z.val = 0) (cz : c ⬝ᵥ z.val = 0) :
    z ∈ Submodule.span ℂ {w} := by
  by_cases nz : z = 0
  · rw [nz]; exact Submodule.zero_mem _
  have e := (normal_triple hy nb nc _ nw bw cw).symm.trans (normal_triple hy nb nc _ nz bz cz)
  have m : z.val ∈ ray w.val := by
    by_contra bad
    obtain ⟨v,hv,t⟩ := separate_vec bad
    have a : v ∈ perp w.val := t _ (in_ray _)
    rw [e] at a
    exact hv a
  obtain ⟨t,d⟩ := Submodule.mem_span_singleton.mp m
  exact Submodule.mem_span_singleton.mpr ⟨t,Subtype.ext d⟩

variable {z : perp r.y} {W : r.pairSpace}

theorem transverse_on_visible (g : r.Covered) (nb : FreeRow r.y b) (nc : normalPair r.y b c)
    (pr : r.preserve b c) (p : r.visible z) (bz : b ⬝ᵥ z.val = 0)
    (nw : W ≠ 0) (bad : ¬ Function.Injective (r.shot b W)) : c ⬝ᵥ z.val ≠ 0 := by
  intro cz
  let S := r.allBlind (r.darkLive W.val)
  have n : S ≠ ⊥ := by
    intro e
    apply nw
    apply Subtype.ext
    apply Matrix.mulVec_injective
    funext v
    have h : (⟨W.val *ᵥ v,_⟩ : perp r.y) ∈ S :=
      r.live_column (W := W) (r.pair_le W.property) v (fun _ m => m.1)
    rw [e,Submodule.mem_bot] at h
    rw [Submodule.coe_zero,zero_mulVec]
    exact congrArg Subtype.val h
  obtain ⟨w,hw,nw'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot n
  have k := r.bad_mask g nb nw bad
  have m := common_column r.g.toFrame.right_ne nb nc nw' (k w hw) (pr _ k w hw) bz cz
  have a : S = ⊤ := p _ (((Submodule.span_singleton_le_iff_mem _ S).mpr hw) m)
  obtain ⟨v,hv,d⟩ := nb
  exact d (k ⟨v,hv⟩ (show _ ∈ S by rw [a]; exact Submodule.mem_top))

end Rank41.Radial

#print axioms Rank41.Radial.transverse_on_visible
