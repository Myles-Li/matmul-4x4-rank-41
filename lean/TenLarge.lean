import TenSection

/-! # Every nonzero scalar projection uses at least three inner directions -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r}


namespace System
variable (g : System t) {f j : TestForm}
include g

theorem present (p : Joint t f j) (m : Seven.Model (sectionSpace t f j) r.y)
    (e : Eligible (entries r.A) (entries r.N)) :
    ∃ q : Seven.Presentation r m, (∀ a, q.s a ∈ muted t f) ∧
      (∀ a, signal 40 j (q.s a) = a) := by
  let _ := Module.addCommMonoidToAddCommGroup ℂ (M := Datum 40)
  let L := (signal 40 j).domRestrict (muted t f)
  have su : Function.Surjective L := by
    intro v
    obtain ⟨_,⟨T,h,rfl⟩,k⟩ := m.net.full.ge (show v ∈ (⊤ : Submodule ℂ V) from Submodule.mem_top)
    exact ⟨⟨_,cut_at h r.y⟩,k⟩
  obtain ⟨d,k⟩ := L.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr su)
  let s := (muted t f).subtype.comp d
  have v (a) : signal 40 j (s a) = a := LinearMap.congr_fun k a
  have inv (a) (l : a ∈ muted t f) : s (signal 40 j a) = a := by
    apply sub_eq_zero.mp
    rw [datum_sub]
    have b := (muted t f).add_mem (d (signal 40 j a)).property ((muted t f).smul_mem (-1) l)
    exact g.joint_faith p b.1 b.2 (by rw [map_add,map_smul,v,neg_one_smul,add_neg_cancel])
  have a (x) : ∃ w, Carries r.F r.i r.j (s.comp (m.p x)) w := by
    obtain ⟨T,hT,b⟩ := m.sur.le (show m.p x ∈ LinearMap.range m.p from ⟨_,rfl⟩)
    have eq : s.comp (m.p x) = T := by
      rw [← b]
      exact LinearMap.ext fun c => inv _ (cut_at hT c)
    rw [eq]
    exact ((t.pool_iff _).mp hT.1).1.2.2
  obtain ⟨u,w⟩ := Seven.choose_words s a
  exact ⟨⟨t.cov,Seven.full_column e,s,u,w⟩,fun a => (d a).property,v⟩

theorem large (e : Eligible (entries r.A) (entries r.N)) (h : Audible t f) :
    3 ≤ finrank ℂ (t.sliceSpace.map (signal 40 f)) := by
  by_contra! l
  obtain ⟨j,p⟩ := g.companion h
  obtain ⟨m⟩ := (g.cut_net p h (Nat.le_of_lt_succ l)).realizes
  obtain ⟨q,a,b⟩ := g.present p m e
  apply Seven.impossible q
  intro c u k
  have d := (t.slice_iff _).mp (a c).1
  have z : pulse 40 r.y (q.s c) = 0 := by
    apply p _ d.2.1
    · rw [← signal_dot,LinearMap.mem_ker.mp (a c).2,dotProduct_zero]
    rw [← signal_dot,b,u]
  obtain ⟨v,w⟩ := t.exact_base g.two d.1 z
  have read (x : V) (hx : vecMulVec x r.y ∈ firstSlot r) :
      t.R (vecMulVec x r.y) v = 0 := by
    rw [← t.core_y,← t.base_decode,w,k x hx]
  have nv : v = 0 := t.row_inj (by
    rw [map_zero]
    exact Prod.ext (read r.x (first_iff.mpr (Slc.X_open r)))
      (read r.p (first_iff.mpr (Slc.P_open r))))
  rw [← b c,← w,nv,map_zero,map_zero]

end System

end Rank41.Ten

#print axioms Rank41.Ten.System.present
#print axioms Rank41.Ten.System.large
