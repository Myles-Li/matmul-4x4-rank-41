import SingularMotion

/-! # Only finitely many plane directions can occur at maximum multiplicity -/

noncomputable section
namespace Rank41.Radial
open Module Matrix Rank41.Incidence
variable {n : ℕ} (r : Radial n)

open Restriction Pencil


open Motion

section
variable {z : perp r.y} {u v : V}

theorem pivot_with_entry (g : r.Covered) (small : finrank ℂ r.simult ≤ 16)
    (al : r.Aligned z u v) (nz : z ≠ 0) (nu : u ≠ 0)
    (see : Sees r.F z.val) (p : r.visible z) :
    ∃ b, ∃ B : r.pairSpace, B.val = vecMulVec z.val u ∧ r.AtColumn b B z ∧ r.family r.y B = 0 ∧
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
  exact ⟨b,B,hB,⟨nb,bz,p,⟨u,v,hB,hm⟩,h,inj⟩,h',r.large_physical g small nb
    ⟨_,w.property,bw,cw⟩ h inj hc ic⟩
end

theorem forced_normal (r : Radial 40) (g : r.Rich) (d : finrank ℂ r.simult = 16)
    (f : finrank ℂ r.E + 3 ≤ finrank ℂ r.pairSpace) (nc : r.NoCross)
    {z : perp r.y} (nz : z ≠ 0) (vz : r.visible z) {u} (a : u ∈ r.slots z) (nu : u ≠ 0) :
    ∃ (b : V) (B : r.pairSpace), r.AtColumn b B z ∧ normalSpace r.y b ∈ r.forbidden ∧
      B.val = vecMulVec z.val u := by
  obtain ⟨v,al⟩ := r.slotmem.mp a
  obtain ⟨b,B,e,p,m,h⟩ := r.pivot_with_entry g.strong.cov d.le al nz nu (r.visible_sees nz vz) vz

  refine ⟨b,B,p,?_,e⟩
  by_contra k
  obtain ⟨c,t,_,w⟩ := r.outside_forbidden p.nb m p.phys k
  obtain ⟨W,nW,hW,l⟩ := r.singular_exists g.strong.cov p t w (by omega)
  obtain ⟨P⟩ := r.projection_exists d
  exact k (r.singular_motion P g.strong.cov g.reg (by decide) nc p.nb nW hW l)

theorem finite_surfaces (r : Radial 40) (g : r.Rich) (d : finrank ℂ r.simult = 16)
    (f : finrank ℂ r.E + 3 ≤ finrank ℂ r.pairSpace) (nc : r.NoCross) :
    ∃ S : Set (Submodule ℂ V), S.Finite ∧ (∀ L ∈ S, finrank ℂ L ≤ 2) ∧
      ∀ z : perp r.y, z ≠ 0 → r.visible z → ∀ u ∈ r.slots z, u ≠ 0 →
        ∃ L ∈ S, z.val ∈ L ∧ (∀ b ∈ Restriction.ann L, ∀ a,
          send r.F (r.surface b a) (vecMulVec z.val u) ∈ r.realWords) := by
  let D := {L ∈ r.forbidden | finrank ℂ L = 2}
  have fin : D.Finite := r.finite_forbidden.subset fun _ a => a.1
  refine ⟨ann '' D,fin.image _,?_,?_⟩
  · rintro _ ⟨L,⟨_,t⟩,rfl⟩
    have h := ann_dim L
    omega
  intro z nz vz u hu nu
  obtain ⟨b,B,p,m,e⟩ := r.forced_normal g d f nc nz vz hu nu
  refine ⟨ann (normalSpace r.y b),⟨_,⟨m,dim_normalSpace r.g.toFrame.right_ne p.nb⟩,rfl⟩,?_,?_⟩
  · apply ann_iff.mpr
    intro t ht
    have a : normalSpace r.y b ≤ perp z.val := sup_le
      ((Submodule.span_singleton_le_iff_mem _ _).mpr ((dotProduct_comm z.val r.y).trans (show r.y ⬝ᵥ z.val = 0 from z.property)))
      ((Submodule.span_singleton_le_iff_mem _ _).mpr ((dotProduct_comm z.val b).trans p.bz))
    exact a ht
  rw [ann_ann]
  intro t ht a
  rw [← e]
  apply r.family_physical _ a
  have l : normalSpace r.y b ≤ LinearMap.ker ((LinearMap.applyₗ B).comp r.family) :=
    sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr (r.family_y B))
      ((Submodule.span_singleton_le_iff_mem _ _).mpr p.phys)
  exact l ht

end Rank41.Radial

#print axioms Rank41.Radial.forced_normal
#print axioms Rank41.Radial.finite_surfaces
