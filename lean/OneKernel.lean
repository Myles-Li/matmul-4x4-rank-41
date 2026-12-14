import BoundSixteen

/-! # Visibility on the support of a single pair -/

noncomputable section
namespace Rank41.Radial
open Module Matrix Rank41.Incidence
variable {n : ℕ} (r : Radial n)

open Restriction Pencil


open Motion
variable {z : perp r.y} {u v : V}

theorem ground_inj (a : ground r.F (r.missing z u) = ⊤)
    {M : Mat4} (g : Respects r.F r.X M)
    (k : send r.F M (vecMulVec z.val u) = 0) : M = 0 := by
  have t (i) (hi : i ∉ r.missing z u) : r.F.left i M = 0 := by
    by_cases e : i ∈ r.I
    · exact g i (r.silent _ e)
    exact (mul_eq_zero.mp (congrFun k i)).resolve_right fun p => hi ((r.missing_iff i).mpr ⟨p,e⟩)
  have l := (Restriction.off_iff _ _).mp (kill_ground _ _ r.correct t)
  apply Matrix.mulVec_injective
  funext x
  rw [zero_mulVec]
  exact l x (a.ge Submodule.mem_top)
theorem support_killed (g : r.Covered) (small : finrank ℂ r.simult ≤ 16)
    (al : r.Aligned z u v) (nz : z ≠ 0) (see : ground r.F (r.missing z u) = ⊤) :
    ∃ w : perp r.y, w ∉ Submodule.span ℂ {z} ∧ ∀ a, r.firstOf z u a *ᵥ w.val = 0 := by
  let U := LinearMap.range (r.firstOf z u)
  have dim : finrank ℂ U = finrank ℂ (r.Γ z u) := LinearMap.finrank_range_of_inj (r.first_inj z u)
  obtain ⟨L,hL⟩ := (send r.F r.X).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr r.xinj)
  let H := L.comp (pack r.F (vecMulVec z.val u))
  have act (x : r.Γ z u) : H (r.firstOf z u x) = r.secondOf z u x := by
    change L (send r.F (r.firstOf z u x) (vecMulVec z.val u)) = _
    rw [r.word_eq]
    exact LinearMap.congr_fun hL _
  have k : ∃ w : perp r.y, w ∉ Submodule.span ℂ {z} ∧ ∀ M : U, M.val *ᵥ w.val = 0 := by
    apply r.second_kernel U.subtype (H.domRestrict U) U.subtype_injective _ nz
    · rintro ⟨_,x,rfl⟩
      exact kill_z x.val.1
    · rintro ⟨_,x,rfl⟩
      change vecMul r.y (H (r.firstOf z u x)) = 0
      rw [act]
      exact x.val.2.property
    · rintro ⟨_,x,rfl⟩ ⟨_,y,rfl⟩
      change r.firstOf z u x * H (r.firstOf z u y) =
        r.firstOf z u y * H (r.firstOf z u x)
      rw [act,act,r.crosses]
    · rintro ⟨_,x,rfl⟩ hx
      have b := r.graph_unseen z u x ((act x).symm.trans hx)
      exact r.ground_inj see (loses x.val.1) b
    · rw [dim]; exact r.graph_large g small al
    · rintro ⟨_,x,rfl⟩
      exact loses x.val.1
  obtain ⟨w,nw,m⟩ := k
  exact ⟨w,nw,fun a => m ⟨_,a,rfl⟩⟩

theorem support_plane (g : r.Covered) (small : finrank ℂ r.simult ≤ 16)
    (al : r.Aligned z u v) (nz : z ≠ 0) (see : ground r.F (r.missing z u) = ⊤) :
    ∃ w : perp r.y, w ∉ Submodule.span ℂ {z} ∧
      ∀ M ∈ r.allowed z, send r.F M (vecMulVec z.val u) ∈ r.realWords ↔ M *ᵥ w.val = 0 := by
  obtain ⟨w,nw,h⟩ := r.support_killed g small al nz see
  have l : LinearMap.range (r.firstOf z u) ≤ r.flat z w := by
    rintro _ ⟨a,rfl⟩
    exact ⟨a.val.1.property,h a⟩
  have eq := Submodule.eq_of_le_of_finrank_le l (by
    rw [LinearMap.finrank_range_of_inj (r.first_inj z u)]
    exact (r.flat_dim nz nw).trans (r.graph_large g small al))
  refine ⟨w,nw,fun M hM => ⟨?_,?_⟩⟩
  · rintro ⟨B,hB,e⟩
    have k : ((⟨M,hM⟩,⟨B,hB⟩) : r.allowed z × r.U) ∈ r.Γ z u := by
      change r.feed z u ⟨M,hM⟩ + -r.xWord ⟨B,hB⟩ = 0
      rw [← sub_eq_add_neg,sub_eq_zero]
      exact Subtype.ext e.symm
    exact h ⟨_,k⟩
  intro t
  obtain ⟨a,rfl⟩ := eq.ge (show M ∈ r.flat z w from ⟨hM,t⟩)
  exact ⟨_,a.val.2.property,(r.word_eq z u a).symm⟩


variable {b c : V} {B : r.pairSpace}

theorem singular_on_support (g : r.Covered) (nb : FreeRow r.y b)
    (phys : r.family b B = 0) (inj : Function.Injective (r.shot b B))
    (nc : normalPair r.y b c) (m : r.Varies b c B) (a : 2 ≤ finrank ℂ (LinearMap.ker (r.family b))) :
    ∃ W : r.pairSpace, W ≠ 0 ∧ r.family b W = 0 ∧ ¬ Function.Injective (r.shot b W) := by
  by_contra! all
  have t : ¬ LinearMap.ker (r.family b) ≤ Submodule.span ℂ {B} := by
    intro l
    have e := (a.trans (Submodule.finrank_mono l)).trans
      (finrank_span_le_card (R := ℂ) {B})
    simp at e
  obtain ⟨W,h,k⟩ := Set.not_subset.mp
    (show ¬ (LinearMap.ker (r.family b) : Set r.pairSpace) ⊆ Submodule.span ℂ {B} from t)
  have nw : W ≠ 0 := fun e => k (e ▸ Submodule.zero_mem _)
  have hW : r.family b W = 0 := h
  apply wide_variation (r.vary_cross g phys m W) (r.transRow_rank g nb nc phys inj)
    ((Submodule.finrank_mono (sup_le (r.physical_thin g phys)
      (r.physical_thin g hW))).trans (r.dim_thin nb).le) inj (all _ nw hW)
  intro t
  change Function.Injective (r.shots b B - t • r.shots b W)
  rw [← map_smul,← map_sub]
  by_cases n : t = 0
  · rw [n,zero_smul,sub_zero]; exact inj
  have nw' : B - t • W ≠ 0 := by
    intro e
    exact k (Submodule.mem_span_singleton.mpr ⟨t⁻¹,by rw [sub_eq_zero.mp e,inv_smul_smul₀ n]⟩)
  exact all _ nw' (by rw [map_sub,map_smul,hW,phys,smul_zero,sub_zero])


end Rank41.Radial

#print axioms Rank41.Radial.support_plane
#print axioms Rank41.Radial.singular_on_support
