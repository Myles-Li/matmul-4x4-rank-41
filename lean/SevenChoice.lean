import SevenCeiling

/-! # Choosing a linear family of compatible words -/

noncomputable section
namespace Rank41.Seven
open Module Matrix Rank41.Incidence Rank41.Radial
open Pencil Restriction Twv

variable {C : Submodule ℂ (End ℂ V)} {y : V}

variable {r : Radial 40} {m : Model C y}

theorem choose_words (s : V →ₗ[ℂ] Datum 40)
    (h : ∀ x, ∃ w, Carries r.F r.i r.j (s.comp (m.p x)) w) :
    ∃ u : X →ₗ[ℂ] Words 40, ∀ x, Carries r.F r.i r.j (s.comp (m.p x)) (u x) := by
  let T : X →ₗ[ℂ] Tensor 40 := (LinearMap.compRight ℂ s).comp m.p
  let G : Submodule ℂ (X × Words 40) :=
    { carrier := {q | Carries r.F r.i r.j (T q.1) q.2}
      zero_mem' := by
        obtain ⟨w,a⟩ := h 0
        have b : Carries r.F r.i r.j (T 0) w := a
        simpa using b.smul 0
      add_mem' := by
        intro a b h k
        change Carries r.F r.i r.j (T (a.1+b.1)) (a.2+b.2)
        rw [map_add]
        exact Twv.Carries.add h k
      smul_mem' := by
        intro c a h
        change Carries r.F r.i r.j (T (c • a.1)) (c • a.2)
        rw [map_smul]
        exact Twv.Carries.smul h c }
  let L := (LinearMap.fst ℂ X (Words 40)).domRestrict G
  have su : Function.Surjective L := by
    intro x
    obtain ⟨w,k⟩ := h x
    exact ⟨⟨(x,w),k⟩,rfl⟩
  obtain ⟨d,a⟩ := L.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr su)
  refine ⟨(LinearMap.snd ℂ X (Words 40)).comp (G.subtype.comp d),?_⟩
  intro x
  have b : (d x).val.1 = x := LinearMap.congr_fun a x
  have k : Carries r.F r.i r.j (T (d x).val.1) (d x).val.2 := (d x).property
  rw [b] at k
  exact k

end Rank41.Seven

#print axioms Rank41.Seven.choose_words
