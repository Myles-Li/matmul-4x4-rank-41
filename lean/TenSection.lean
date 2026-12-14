import TenJoint

/-! # Extracting a seven-dimensional symmetric section -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r}


variable {f j : TestForm}

abbrev sectionSpace (t : Twv.Frame r) (f j : TestForm) :=
  (cut t f).map (shape 40 j)

namespace System
variable (g : System t)
include g

theorem cut_rank (p : Joint t f j) {T : Tensor 40} (m : T ∈ cut t f)
    (n : shape 40 j T ≠ 0) (y : shape 40 j T r.y = 0) : 2 ≤ rk (shape 40 j T) := by
  have z (c) (e : shape 40 j T c = 0) : T c = 0 :=
    g.joint_faith p (cut_at m c).1 (cut_at m c).2 e
  obtain ⟨u,rfl⟩ := t.exact_field g.two ((t.pool_iff _).mp m.1).1 (z _ y)
  have q : u ≠ 0 := by
    intro b
    apply n
    apply LinearMap.ext
    intro c
    rw [shape_eq,t.field_eq,b,map_zero,map_zero,map_zero]
    rfl
  apply (grid_rank g.no q).trans
  apply rk_mono
  intro c k
  have v := z c k
  rw [t.field_eq] at v
  have l := t.base_inj (v.trans (map_zero _).symm)
  change r.slice c u = 0
  rw [← t.read,l,map_zero]

theorem cut_net (p : Joint t f j) (h : Audible t f)
    (k : finrank ℂ (t.sliceSpace.map (signal 40 f)) ≤ 2) :
    Seven.Net (sectionSpace t f j) r.y := by
  let _ := Module.addCommMonoidToAddCommGroup ℂ (M := Datum 40)
  let _ := tensor_finite (n := 40)
  obtain ⟨d,v⟩ := g.low_cut h k
  refine ⟨r.g.toFrame.right_ne,?_,?_,?_,?_⟩
  · have q : cut t f ⊓ LinearMap.ker (shape 40 j) = ⊥ := by
      apply bot_unique
      exact fun _ m => g.cut_faith p m.1 m.2
    have w := balance (cut t f) (shape 40 j)
    rwa [q,finrank_bot,add_zero,d] at w
  · rintro _ ⟨T,m,rfl⟩
    exact symmetric j ((t.pool_iff _).mp m.1).1
  · let E := atPoint (cut t f) r.y
    have q : E ⊓ LinearMap.ker (signal 40 j) = ⊥ := by
      apply bot_unique
      rintro _ ⟨⟨T,m,rfl⟩,z⟩
      exact g.joint_faith p (cut_at m _).1 (cut_at m _).2 z
    have w := balance E (signal 40 j)
    rw [q,finrank_bot,add_zero] at w
    have m : E.map (signal 40 j) ≤ atPoint (sectionSpace t f j) r.y := by
      rintro _ ⟨_,⟨T,m,rfl⟩,rfl⟩
      exact ⟨_,⟨T,m,rfl⟩,rfl⟩
    apply Submodule.eq_of_le_of_finrank_le le_top
    rw [finrank_top,dimV]
    exact v.ge.trans (w.ge.trans (Submodule.finrank_mono m))
  rintro _ ⟨T,m,rfl⟩
  exact g.cut_rank p m

end System

end Rank41.Ten

#print axioms Rank41.Ten.System.cut_net
