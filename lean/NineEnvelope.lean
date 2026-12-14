import NineCeiling

/-! # A physical envelope chosen before the radial direction -/

noncomputable section
namespace Rank41.Nine
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv
open CoefficientRankSum RectangularCompletion

variable {r s : Radial 40} {t : Twv.Frame r}


abbrev Formula40 := Square ℂ (Fin 40)
abbrev Indices := Fin 40 × Fin 40
abbrev Masks := Finset (Fin 40)

abbrev firstSpace (F : Formula40) (i j : Fin 40) := LinearMap.ker ((F.left i).prod (F.left j))
abbrev horizontal (r : Radial 40) := perp (axis0 r)
abbrev plane (r : Radial 40) := Ten.Horizontal.Section (horizontal r) r.y

def Envelope (F : Formula40) (i j : Fin 40) (W : Submodule ℂ Mat4) :=
  finrank ℂ W ≤ 9 ∧ W ≤ columnsIn (perp (normal F i j)) ∧
  ∃ U : Submodule ℂ (Tensor 40), finrank ℂ U = 6 ∧
    U ≤ system F i j ⊓ LinearMap.ker (LinearMap.applyₗ (normal F i j)) ∧
    (∀ c, finrank ℂ (atPoint U c) ≤ 4) ∧
    ∀ T ∈ U, ∀ M ∈ firstSpace F i j, (∀ u, T (vecMul u M) = 0) → blocks F M T ∈ W

def envelope (F : Formula40) (i j : Fin 40) := Classical.epsilon (Envelope F i j)

abbrev region (r : Radial 40) := envelope r.F r.i r.j

namespace Section
variable (d : Section r s t) (k : RegularAt r.F r.y)
include d k

theorem envelope_spec : Envelope r.F r.i r.j (region r) := by
  obtain ⟨m⟩ := d.model k
  apply Classical.epsilon_spec
  refine ⟨sectionAt m.physical (horizontal r),
    (Submodule.finrank_mono inf_le_left).trans (m.ceiling d),inf_le_right,
    layer t,d.layer_dim k,?_,?_,?_⟩
  · intro T h
    exact ⟨h.1.1,h.2⟩
  · intro c
    let _ := sub_finite (faces t)
    apply le_trans _ (d.face_dim k).le
    apply Submodule.finrank_mono
    rintro _ ⟨T,h,rfl⟩
    exact (d.face_eq k).ge (on_sheet h _)
  intro T h M l u
  refine ⟨m.contains d k h M l u,fun x => ?_⟩
  change axis0 r ⬝ᵥ (blocks r.F M T *ᵥ x) = 0
  rw [dotProduct_mulVec,blocks_row,show T (axis0 r) = 0 from h.2,
    ← readAt_eq,map_zero,zero_dotProduct]

theorem realizes {T : Tensor 40} (h : T ∈ rim t) : Ten.Horizontal.Realizes r (region r) T := by
  obtain ⟨_,_,U,z,u,v,w⟩ := d.envelope_spec k
  let _ := tensor_finite (n := 40)
  let _ := Module.addCommMonoidToAddCommGroup ℂ (M := Tensor 40)
  have j : U ⊓ LinearMap.ker (LinearMap.applyₗ r.y) ≤ rim t := by
    rintro X ⟨a,b⟩
    have p := u a
    have l : X r.y ∈ t.sliceSpace := by rw [show X r.y = 0 from b];exact t.sliceSpace.zero_mem
    exact ⟨⟨d.into_pool p.1 l,p.2⟩,b⟩
  have g := balance U (LinearMap.applyₗ r.y)
  rw [z] at g
  have e := Submodule.eq_of_le_of_finrank_le j (by
    rw [d.rim_dim]
    exact (show ∀ a b : ℕ, a+b=6 → a≤4 → 2≤b by intros;omega) _ _ g (v r.y))
  exact w _ (e.ge h).1

end Section

end Rank41.Nine

#print axioms Rank41.Nine.Section.envelope_spec
#print axioms Rank41.Nine.Section.realizes
