import OneKernel

/-! # Finite planes for a single fully supported pair -/

noncomputable section
namespace Rank41.Radial
open Module Matrix Rank41.Incidence
variable {n : ℕ} (r : Radial n)

open Restriction Pencil


open Motion

section
variable {z : perp r.y} {u v : V}

theorem pivot_on_support (g : r.Covered) (small : finrank ℂ r.simult ≤ 16)
    (al : r.Aligned z u v) (nz : z ≠ 0) (_nu : u ≠ 0)
    (p : ground r.F (r.missing z u) = ⊤) :
    ∃ b, ∃ B : r.pairSpace, B.val = vecMulVec z.val u ∧ FreeRow r.y b ∧ b ⬝ᵥ z.val = 0 ∧ r.family b B = 0 ∧ Function.Injective (r.shot b B) ∧ r.family r.y B = 0 ∧
      finrank ℂ r.pairSpace ≤ finrank ℂ r.E + 1 + finrank ℂ (LinearMap.ker (r.family b)) := by
  let B : r.pairSpace := ⟨vecMulVec z.val u,(r.pair_mem _).mpr ⟨_,al⟩⟩
  have hB : B.val = vecMulVec z.val u := rfl
  have hm : r.mate B = vecMulVec z.val v := r.xinj ((r.mate_eq B).trans
    (show send r.F r.P B.val = _ from Eq.symm al))
  obtain ⟨w,nw,k⟩ := r.support_plane g small al nz p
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
  have inj : Function.Injective (r.shot b B) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro t e
    rw [shot_apply,hB] at e
    exact r.panel_inj nb ((r.ground_inj p (r.panel_off g b t) e).trans (map_zero _).symm)
  exact ⟨b,B,hB,nb,bz,h,inj,h',r.large_physical g small nb
    ⟨_,w.property,bw,cw⟩ h inj hc ic⟩
end

theorem single_normal (r : Radial 40) (g : r.Rich) (d : finrank ℂ r.simult = 16)
    (f : finrank ℂ r.E + 3 ≤ finrank ℂ r.pairSpace) (nc : r.NoCross)
    {z : perp r.y} (nz : z ≠ 0) {u} (a : u ∈ r.slots z) (nu : u ≠ 0)
    (vz : ground r.F (r.missing z u) = ⊤) :
    ∃ (b : V) (B : r.pairSpace), FreeRow r.y b ∧ b ⬝ᵥ z.val = 0 ∧ r.family b B = 0 ∧ normalSpace r.y b ∈ r.forbidden ∧
      B.val = vecMulVec z.val u := by
  obtain ⟨v,al⟩ := r.slotmem.mp a
  obtain ⟨b,B,e,nb,bz,phys,inj,m,h⟩ := r.pivot_on_support g.strong.cov d.le al nz nu vz

  refine ⟨b,B,nb,bz,phys,?_,e⟩
  by_contra k
  obtain ⟨c,t,_,w⟩ := r.outside_forbidden nb m phys k
  obtain ⟨W,nW,hW,l⟩ := r.singular_on_support g.strong.cov nb phys inj t w (by omega)
  obtain ⟨P⟩ := r.projection_exists d
  exact k (r.singular_motion P g.strong.cov g.reg (by decide) nc nb nW hW l)

theorem one_surfaces (r : Radial 40) (g : r.Rich) (d : finrank ℂ r.simult = 16)
    (f : finrank ℂ r.E + 3 ≤ finrank ℂ r.pairSpace) (nc : r.NoCross) :
    ∃ S : Set (Submodule ℂ V), S.Finite ∧ (∀ L ∈ S, finrank ℂ L ≤ 2) ∧
      ∀ z : perp r.y, z ≠ 0 → ∀ u ∈ r.slots z, u ≠ 0 → ground r.F (r.missing z u) = ⊤ →
        ∃ L ∈ S, z.val ∈ L ∧ (∀ b ∈ Restriction.ann L, ∀ a,
          send r.F (r.surface b a) (vecMulVec z.val u) ∈ r.realWords) := by
  let D := {L ∈ r.forbidden | finrank ℂ L = 2}
  have fin : D.Finite := r.finite_forbidden.subset fun _ a => a.1
  refine ⟨ann '' D,fin.image _,?_,?_⟩
  · rintro _ ⟨L,⟨_,t⟩,rfl⟩
    have h := ann_dim L
    omega
  intro z nz u hu nu vz
  obtain ⟨b,B,nb,bz,phys,m,e⟩ := r.single_normal g d f nc nz hu nu vz
  refine ⟨ann (normalSpace r.y b),⟨_,⟨m,dim_normalSpace r.g.toFrame.right_ne nb⟩,rfl⟩,?_,?_⟩
  · apply ann_iff.mpr
    intro t ht
    have a : normalSpace r.y b ≤ perp z.val := sup_le
      ((Submodule.span_singleton_le_iff_mem _ _).mpr ((dotProduct_comm z.val r.y).trans (show r.y ⬝ᵥ z.val = 0 from z.property)))
      ((Submodule.span_singleton_le_iff_mem _ _).mpr ((dotProduct_comm z.val b).trans bz))
    exact a ht
  rw [ann_ann]
  intro t ht a
  rw [← e]
  apply r.family_physical _ a
  have l : normalSpace r.y b ≤ LinearMap.ker ((LinearMap.applyₗ B).comp r.family) :=
    sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr (r.family_y B))
      ((Submodule.span_singleton_le_iff_mem _ _).mpr phys)
  exact l ht

end Rank41.Radial

#print axioms Rank41.Radial.single_normal
#print axioms Rank41.Radial.one_surfaces
