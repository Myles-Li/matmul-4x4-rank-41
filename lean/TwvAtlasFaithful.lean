import TwvAtlasRank

/-! # A faithful seed from a stable two-space -/

noncomputable section
namespace Rank41.Twv
open Module Matrix Rank41.Incidence Rank41.Radial
variable {n : ℕ} {r : Radial n}


open Pencil Extn

namespace Atlas
variable (b : Atlas r)
include b

theorem faithful_seed :
    ∃ (u : Two) (c : V), u ≠ 0 ∧ b.toBand.action c u = 0 ∧ FreeRow r.y c ∧
      ∀ M ∈ firstSlot r, send r.F M (b.J u).val = 0 → M = 0 := by
  obtain ⟨d,c,_,hc,hd,q,p⟩ := faithful_line r b.toFrame.cov b.no Motion.general_all
  have fre (z : ℂ) : FreeRow r.y (d + z • c) := by
    obtain ⟨v,hy,cv,dv⟩ := hd
    exact ⟨v,hy,by rw [add_dotProduct,smul_dotProduct,cv,smul_zero,add_zero]; exact dv⟩
  have some : ∃ (u : Two) (e : V), u ≠ 0 ∧ b.toBand.action e u = 0 ∧
      FreeRow r.y e ∧ Entire r e := by
    rcases singular_member (b.toBand.action c) (b.toBand.action d)
      (by rw [dim_two]; decide) le_rfl with ⟨u,hu,k⟩ | ⟨z,u,hu,k⟩
    · exact ⟨u,c,hu,k,hc,q⟩
    · exact ⟨u,d + -z • c,hu,by rw [map_add,map_smul,LinearMap.add_apply,
        LinearMap.smul_apply,k,neg_smul,add_neg_cancel],fre _,p _⟩

  obtain ⟨u,e,nu,z,h,j⟩ := some
  refine ⟨u,e,nu,z,h,?_⟩
  intro M hM eq
  by_contra bad
  have m : M ∈ firstDomain r := ⟨(first_iff.mp hM).1,(first_iff.mp hM).2⟩
  apply j ⟨M,m⟩ (fun f => bad (congrArg Subtype.val f)) (b.J u)
    (fun z => nu (b.inj (z.trans (map_zero _).symm))) _ eq
  rw [Radial.onPlane,LinearMap.mem_ker,← b.toFrame.read,← b.toBand.action_eq,z,map_zero,map_zero]

theorem killed_func {u : Two} (hu : u ≠ 0) {c : V} (hc : b.toBand.action c u = 0) :
    ∃ a d : ℂ, (a ≠ 0 ∨ d ≠ 0) ∧ ∀ v, axis a d (b.toBand.action c v) = 0 := by
  have bad : LinearMap.range (b.toBand.action c) ≠ ⊤ := by
    intro e
    have i := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mpr
      (LinearMap.range_eq_top.mp e)
    exact hu (i (hc.trans (map_zero _).symm))
  obtain ⟨v,hv⟩ : ∃ v, v ∉ LinearMap.range (b.toBand.action c) := by
    by_contra! h
    exact bad (top_unique fun v _ => h v)
  obtain ⟨g,ng,k⟩ := Submodule.exists_le_ker_of_notMem hv
  let L := g
  let a := L (1,0)
  let d := L (0,1)
  have fe (w : Two) : axis a d w = g w := by
    have hw : w.1 • ((1,0) : Two) + w.2 • ((0,1) : Two) = w :=
      Prod.ext (by simp) (by simp)
    have f := congrArg L hw
    rw [map_add,map_smul,map_smul] at f
    change w.1 * a + w.2 * d = g w at f
    rw [mul_comm,mul_comm _ d] at f
    exact f
  refine ⟨a,d,?_,fun w => (fe _).trans (k ⟨w,rfl⟩)⟩
  by_contra! h
  apply ng
  rw [← fe,axis,h.1,h.2,zero_smul,zero_smul,zero_add,LinearMap.zero_apply]

end Atlas

end Rank41.Twv

#print axioms Rank41.Twv.Atlas.faithful_seed
#print axioms Rank41.Twv.Atlas.killed_func

