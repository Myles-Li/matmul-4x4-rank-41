import NineNormal

/-! # Reduction to two physical words on a fixed hyperplane section -/

noncomputable section
namespace Rank41.Nine
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv
open CoefficientRankSum RectangularCompletion

variable {r s : Radial 40} {t : Twv.Frame r}


def normal (F : Square ℂ (Fin 40)) (i j : Fin 40) : V :=
  Classical.epsilon (Silent F i j)

abbrev axis0 (r : Radial 40) := normal r.F r.i r.j

structure Section (r s : Radial 40) (t : Twv.Frame r) : Prop extends Case r s t where
  silent : Silent r.F r.i r.j (axis0 r)
  two : finrank ℂ (r.onPlane (axis0 r)) = 2

theorem reduction {κ : Type} [Finite κ]
    (P : Square ℂ (Fin 40) → V → Prop) (pP : ∀ F, Selectable (P F))
    (L : Square ℂ (Fin 40) → κ → Submodule ℂ V)
    (F : Square ℂ (Fin 40)) (h : Correct F) :
    ∃ (r s : Radial 40) (t : Twv.Frame r), Section r s t ∧ P r.F r.y ∧ Outside (L r.F) r.y := by
  obtain ⟨r,s,m,a,b,e,u,v,⟨g,p⟩,⟨k,_⟩,w,z⟩ := low_twins
    (fun G y => good G y ∧ P G y) (fun G => (good_choice G).and (pP G))
    (fun G => Sum.elim (checks G) (L G)) F h
  have j : Ready r := ⟨a,u,g,fun i => w (.inl i)⟩
  have l : Ready s := ⟨b,v,k,fun i => z (.inl i)⟩
  obtain ⟨t,d⟩ := Ready.reduce m e j l
  have q : Silent r.F r.i r.j (axis0 r) :=
    Classical.epsilon_spec (silent_exists m.toMirror (Ready.narrow m.toMirror j l t d.loss))
  exact ⟨r,s,t,⟨d,q,by rw [plane_eq m.toMirror q];exact d.exactly l.reg.1.1 l.plane⟩,
    p,fun i => w (.inr i)⟩

end Rank41.Nine

#print axioms Rank41.Nine.reduction
