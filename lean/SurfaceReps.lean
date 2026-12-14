import LineTransfers

/-! # Representing the four additional directions -/

noncomputable section
namespace Rank41.Radial
open Module Matrix Rank41.Incidence
variable {n : ℕ} (r : Radial n)

open Motion


variable {b c : V} {B W : r.pairSpace}

theorem family_sub (g : r.Covered) (k : W ∈ r.onPlane b) :
    LinearMap.range (r.family b W) ≤ r.extra := by
  rintro _ ⟨a,rfl⟩
  let u : T := (a,0,0)
  exact ⟨⟨_,r.shot_simult g k ⟨u,rfl⟩⟩,r.shot_family _ _ u⟩

theorem representative (g : r.Covered) (small : finrank ℂ r.simult ≤ 16)
    (hc : B ∈ r.onPlane c) (ic : Function.Injective (r.family c B)) (w : W ∈ r.onPlane b) :
    ∃ A : T →ₗ[ℂ] V, ∀ u : T, r.shot b W u - send r.F (r.surface c (A u)) B.val ∈ r.realWords := by
  have e : LinearMap.range (r.family c B) = r.extra := by
    apply Submodule.eq_of_le_of_finrank_le (r.family_sub g hc)
    rw [LinearMap.finrank_range_of_inj ic,dimV]
    exact (show ∀ d l : ℕ, 12+d=l → l≤16 → d≤4 by intros; omega) _ _ r.dim_extra small
  obtain ⟨L,hL⟩ := (r.family c B).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr ic)
  refine ⟨L.comp ((r.family b W).comp head),fun u => ?_⟩
  apply (Submodule.Quotient.mk_eq_zero r.realWords).mp
  change r.realWords.mkQ (_ - _) = 0
  rw [map_sub,shot_family,← family_apply,sub_eq_zero]
  change r.family b W u.1 = r.family c B (L (r.family b W u.1))
  obtain ⟨x,hx⟩ := e.ge (r.family_sub g w (show r.family b W u.1 ∈ _ from ⟨_,rfl⟩))
  rw [← hx,show L (r.family c B x) = x from LinearMap.congr_fun hL x]

theorem family_line (g : r.Covered) (small : finrank ℂ r.simult ≤ 16)
    (nb : FreeRow r.y b) (nc : normalPair r.y b c) (h : r.family b B = 0)
    (inj : Function.Injective (r.shot b B)) (hc : B ∈ r.onPlane c)
    (ic : Function.Injective (r.family c B)) (w : W ∈ r.onPlane b) :
    r.family b W ∈ Submodule.span ℂ {r.family c B} := by
  obtain ⟨A,ha⟩ := r.representative g small hc ic w
  let H := fun u => r.splitWord (r.shot b W u - send r.F (r.surface c (A u)) B.val)
  have eq (u v : T) : r.decode (r.panel b v) (r.shot b W u) =
      vecMulVec v.1 (vecMul b (H u)) + vecMulVec (A u) (r.transRow b c B v) := by
    have x := r.decode_x (r.panel b v) (r.panel_off g _ _) (H u)
    rw [panel_mul _ _ _ _ (r.split_real (ha u)).1,show send r.F r.X (H u) = _ from
      (r.split_real (ha u)).2,map_sub,decode_exchange _ (r.panel b v) (r.surface c (A u)),
      ← r.shot_apply b B v,← (physical_at h v).2,decode_x _ _ (r.surface_off g _ _),
      surface_mul _ _ _ _ (physical_at h v).1] at x
    exact sub_eq_iff_eq_add.mp x
  obtain ⟨t,ht⟩ := scalar_of_exchange A (r.transRow b c B) (fun u => vecMul b (H u))
    (r.transRow_rank g nb nc h inj) (fun u v => by
      rw [← eq,← eq,shot_apply,shot_apply,decode_exchange])
  refine Submodule.mem_span_singleton.mpr ⟨t,?_⟩
  apply LinearMap.ext
  intro a
  have p : r.realWords.mkQ (_ - _) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr (ha (a,0,0))
  rw [map_sub,shot_family,← family_apply,ht,map_smul,sub_eq_zero] at p
  exact p.symm

theorem large_physical (g : r.Covered) (small : finrank ℂ r.simult ≤ 16)
    (nb : FreeRow r.y b) (nc : normalPair r.y b c) (h : r.family b B = 0)
    (inj : Function.Injective (r.shot b B)) (hc : B ∈ r.onPlane c)
    (ic : Function.Injective (r.family c B)) :
    finrank ℂ r.pairSpace ≤ finrank ℂ r.E + 1 + finrank ℂ (LinearMap.ker (r.family b)) := by
  have l : LinearMap.range ((r.family b).domRestrict (r.onPlane b)) ≤
      Submodule.span ℂ {r.family c B} := by
    rintro _ ⟨x,rfl⟩
    exact r.family_line g small nb nc h inj hc ic x.property
  have d : finrank ℂ (Submodule.span ℂ {r.family c B}) ≤ 1 := by
    simpa using finrank_span_le_card (R := ℂ) ({r.family c B} : Set (V →ₗ[ℂ] r.wordQuot))
  rw [← (r.family b).finrank_range_add_finrank_ker]
  exact Nat.add_le_add ((rk_restrict (r.slice b) (r.family b)).trans
    (Nat.add_le_add (Submodule.finrank_le _) ((Submodule.finrank_mono l).trans d))) le_rfl

end Rank41.Radial

#print axioms Rank41.Radial.large_physical
