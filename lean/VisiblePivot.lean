import ColumnVariation

/-! # The plane and a complementary row from a visible pair -/

noncomputable section
namespace Rank41.Radial
open Module Matrix Rank41.Incidence
variable {n : ℕ} (r : Radial n)

open Motion


open Pencil
variable {z w : perp r.y} {b c : V} {u v : V}

theorem complementary (nw : w ∉ Submodule.span ℂ {z}) :
    ∃ b c : V, FreeRow r.y b ∧ b ⬝ᵥ z.val = 0 ∧ b ⬝ᵥ w.val = 0 ∧
      c ⬝ᵥ z.val = 0 ∧ c ⬝ᵥ w.val ≠ 0 := by
  have nw' : w.val ∉ ray z.val := by
    intro m
    obtain ⟨s,e⟩ := Submodule.mem_span_singleton.mp m
    exact nw (Submodule.mem_span_singleton.mpr ⟨s,Subtype.ext e⟩)
  obtain ⟨c,cz,cw⟩ := independent_test nw'
  have k : ¬ perp r.y ≤ ray z.val ⊔ ray w.val := by
    intro h
    have d := (Submodule.finrank_mono h).trans (dim_plane _ _)
    rw [perp_dim r.g.toFrame.right_ne] at d
    contradiction
  obtain ⟨t,mt,nt⟩ := SetLike.not_le_iff_exists.mp k
  obtain ⟨b,tb,h⟩ := separate_vec nt
  exact ⟨b,c,⟨t,mt,by rwa [dotProduct_comm]⟩,by
    rw [dotProduct_comm]; exact h _ (Submodule.mem_sup_left (in_ray _)),by
    rw [dotProduct_comm]; exact h _ (Submodule.mem_sup_right (in_ray _)),cz,cw.trans_ne one_ne_zero⟩

theorem visible_injection {B : r.pairSpace} (hb : B.val = vecMulVec z.val u)
    (see : Sees r.F z.val) (nu : u ≠ 0) (nb : FreeRow r.y b) :
    Function.Injective (r.shot b B) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro t e
  rw [shot_apply,hb] at e
  have k : r.panel b t ∈ unseen r.F (vecMulVec z.val u) := e
  rw [Submodule.finrank_eq_zero.mp (see _ nu),Submodule.mem_bot] at k
  exact r.panel_inj nb (k.trans (map_zero _).symm)

theorem pivot_family (g : r.Covered) (small : finrank ℂ r.simult ≤ 16)
    (al : r.Aligned z u v) (nz : z ≠ 0) (nu : u ≠ 0)
    (see : Sees r.F z.val) (p : r.visible z) :
    ∃ b B, r.AtColumn b B z ∧ r.family r.y B = 0 ∧
      finrank ℂ r.pairSpace ≤ finrank ℂ r.E + 1 + finrank ℂ (LinearMap.ker (r.family b)) := by
  let B : r.pairSpace := ⟨vecMulVec z.val u,(r.pair_mem _).mpr ⟨_,al⟩⟩
  have hB : B.val = vecMulVec z.val u := rfl
  have hm : r.mate B = vecMulVec z.val v := r.xinj ((r.mate_eq B).trans
    (show send r.F r.P B.val = _ from Eq.symm al))
  obtain ⟨w,nw,k⟩ := r.kernel_plane g small al nz nu see
  obtain ⟨b,c,nb,bz,bw,cz,cw⟩ := r.complementary nw
  have t (a : V) (az : a ⬝ᵥ z.val = 0) (x : V) :
      r.family a B x = 0 ↔ (a ⬝ᵥ w.val) • x = 0 := by
    rw [family_apply,hB,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero,
      k _ ((r.allowed_iff _).mpr ⟨by rw [surface_at,az,zero_smul],r.surface_off g _ _⟩),
      surface_at]
  have h : r.family b B = 0 := LinearMap.ext fun x => (t b bz x).mpr (by rw [bw,zero_smul])
  have h' : r.family r.y B = 0 :=
    LinearMap.ext fun x => (t _ z.property x).mpr (by rw [show r.y ⬝ᵥ w.val = 0 from w.property,zero_smul])
  have ic : Function.Injective (r.family c B) := (injective_iff_map_eq_zero _).mpr
    fun x hx => (smul_eq_zero.mp ((t _ cz x).mp hx)).resolve_left cw
  have hc : B ∈ r.onPlane c := by
    rw [onPlane_iff,hB,hm,vecMul_vecMulVec,vecMul_vecMulVec,cz,zero_smul,zero_smul]
    exact ⟨rfl,rfl⟩
  have inj := r.visible_injection hB see nu nb
  exact ⟨b,B,⟨nb,bz,p,⟨u,v,hB,hm⟩,h,inj⟩,h',r.large_physical g small nb
    ⟨_,w.property,bw,cw⟩ h inj hc ic⟩

end Rank41.Radial

#print axioms Rank41.Radial.pivot_family
