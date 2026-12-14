import SevenChoice

/-! # Recovering the presentation from a seven-dimensional symmetric system -/

noncomputable section
namespace Rank41.Seven
open Module Matrix Rank41.Incidence Rank41.Radial
open Pencil Restriction Twv

variable {r : Radial 40} {t : Twv.Frame r} {f : TestForm}


open Column

theorem full_column (e : Eligible (entries r.A) (entries r.N)) :
    Model.FullColumn (firstSlot r) := by
  intro z n
  change Function.Surjective (column r z)
  by_contra bad
  have l : finrank ℂ (LinearMap.range (column r z)) < 4 := by
    by_contra! a
    exact bad (LinearMap.range_eq_top.mp (Submodule.eq_of_le_of_finrank_le le_top
      (by rw [finrank_top,dimV];exact a)))
  have t := ann_dim (LinearMap.range (column r z))
  obtain ⟨v,m,u⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show ann (LinearMap.range (column r z)) ≠ ⊥ by intro h;rw [h,finrank_bot] at t;omega)
  have a : vecMulVec v z ∈ orthMat (firstSlot r) := by
    apply (orthMat_iff _ _).mpr
    intro M h
    rw [pairing_swap,pairing_outer]
    exact ann_iff.mp m _ ⟨⟨M,h⟩,rfl⟩
  exact vecMulVec_ne_zero u n (first_clean e a (Matrix.rank_vecMulVec_le _ _))

abbrev systemOf (t : Twv.Frame r) (f : TestForm) := t.pool.map (shape 40 f)

def Inverse (t : Twv.Frame r) (f : TestForm) (s : V →ₗ[ℂ] Datum 40) :=
  ∀ u ∈ t.sliceSpace, s (Twv.signal 40 f u) = u

theorem bridge (q : t.Seven f) (e : Eligible (entries r.A) (entries r.N)) :
    ∃ (m : Model (systemOf t f) r.y) (p : Presentation r m),
      Inverse t f p.s ∧ (∀ a, p.s a ∈ t.sliceSpace) ∧ (∀ a, Twv.signal 40 f (p.s a) = a) := by
  have g : Net (systemOf t f) r.y :=
    ⟨r.g.toFrame.right_ne,q.1.2.2.1,q.1.2.2.2.1,q.2.1,q.2.2.1⟩
  obtain ⟨m⟩ := g.realizes
  let L := (Twv.signal 40 f).domRestrict t.sliceSpace
  have a : Function.Surjective L := by
    intro x
    obtain ⟨b,h,k⟩ := q.1.2.1.ge (show x ∈ (⊤ : Submodule ℂ V) from Submodule.mem_top)
    exact ⟨⟨b,h⟩,k⟩
  obtain ⟨d,j⟩ := L.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr a)
  let s := t.sliceSpace.subtype.comp d
  have v (x) : Twv.signal 40 f (s x) = x := LinearMap.congr_fun j x
  have b : Inverse t f s := by
    intro u h
    apply sub_eq_zero.mp
    rw [datum_sub]
    apply q.2.2.2 _ (t.sliceSpace.add_mem (d _).property (t.sliceSpace.smul_mem _ h))
    rw [map_add,map_smul,neg_one_smul,← sub_eq_add_neg,sub_eq_zero]
    exact v _
  have h (x) : ∃ w, Carries r.F r.i r.j (s.comp (m.p x)) w := by
    obtain ⟨T,hT,k⟩ := m.sur.le (show m.p x ∈ LinearMap.range m.p from ⟨_,rfl⟩)
    obtain ⟨l,u⟩ := (t.pool_iff _).mp hT
    have z : s.comp (m.p x) = T := by
      rw [← k]
      exact LinearMap.ext fun a => b _ (u a)
    rw [z]
    exact l.2.2
  obtain ⟨u,c⟩ := choose_words s h
  exact ⟨m,⟨t.cov,full_column e,s,u,c⟩,b,fun x => (d x).property,v⟩

end Rank41.Seven

#print axioms Rank41.Seven.bridge
