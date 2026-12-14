import LinkEvaluation

/-! # Word channels on the two dual spaces -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r} {d : Chart t} (m : Model d)


namespace Model

theorem choose_words : ∃ u : X →ₗ[ℂ] Words 40, ∀ x, Carries r.F r.i r.j (m.p x) (u x) := by
  have h (x : X) : ∃ w, Carries r.F r.i r.j (m.p x) w :=
    ((t.pool_iff _).mp (m.sur.le ⟨x,rfl⟩)).1.2.2
  let G : Submodule ℂ (X × Words 40) :=
    { carrier := {q | Carries r.F r.i r.j (m.p q.1) q.2}
      zero_mem' := by
        obtain ⟨w,a⟩ := h 0
        have b : Carries r.F r.i r.j (m.p 0) w := a
        simpa using b.smul 0
      add_mem' := by
        intro a b h k
        change Carries r.F r.i r.j (m.p (a.1+b.1)) (a.2+b.2)
        rw [map_add]
        exact Twv.Carries.add h k
      smul_mem' := by
        intro c a h
        change Carries r.F r.i r.j (m.p (c • a.1)) (c • a.2)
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
  have k : Carries r.F r.i r.j (m.p (d x).val.1) (d x).val.2 := (d x).property
  rw [b] at k
  exact k

def word : X →ₗ[ℂ] Words 40 := m.choose_words.choose

def channel (i : Fin 40) : End ℂ DualX :=
  (LinearMap.compRight ℂ ((LinearMap.proj i).comp m.word)).comp m.link

theorem channel_at (i : Fin 40) (l : DualX) (x : X) :
    m.channel i l x = m.word (m.link l x) i := rfl

theorem channel_shift (i : Fin 40) (a : V) (l : DualX) :
    m.channel i (l.comp (m.A a)) = m.shift a (m.channel i l) := by
  apply LinearMap.ext
  intro x
  rw [m.shift_at,m.channel_at,m.channel_at,m.link_shift,LinearMap.comp_apply]

theorem response_shift (a : V) (f : Source r) (l : DualX) :
    m.response f (l.comp (m.A a)) = m.response (f.comp (m.shift a)) l := by
  have s (x : X) (M : firstSlot r) : (simple x M).comp (m.shift a) = simple (m.B a x) M := rfl
  have c : f.comp (m.shift a) = ∑ i, (simple (unitX i) (f (coord i))).comp (m.shift a) := by
    apply LinearMap.ext
    intro x
    rw [LinearMap.comp_apply]
    conv_lhs => rw [expansion f,LinearMap.sum_apply]
    rw [LinearMap.sum_apply];rfl
  rw [c]
  conv_lhs => rw [expansion f]
  rw [map_sum,map_sum,LinearMap.sum_apply,LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun i _ => by
    rw [s,m.response_simple,m.response_simple,m.link_shift,LinearMap.comp_apply]

end Model

end Rank41.Ten

#print axioms Rank41.Ten.Model.channel_shift
#print axioms Rank41.Ten.Model.response_shift
