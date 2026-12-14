import ExtraAugVolume

/-! # A moving normal for four constrained images -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter

open Poles
variable {r : Radial 40} {s : Split r} {b : V} {B : r.pairSpace} {J : Finset (Fin 40)}


namespace Face
variable (p : Face s) (f : Arc s)

def completeRows (w : V) (b : V) (B : r.pairSpace) :=
  ∀ x : V, w ⬝ᵥ x = 0 → (∀ i, p.inner b B i *ᵥ x = 0) → x = 0

theorem depth_small (i : Fin 4) : depth i ≤ 1 := by fin_cases i <;> decide

theorem aug_normal {w : V}
    (h : ∀ t, ¬ p.completeRows w (f.a+t • f.b) (f.u t)) :
    ∃ (u : ℂ → V) (v : V) (d : ℕ), Runs u d v ∧ v ≠ 0 ∧ (∀ t, u t ≠ 0) ∧
      (∀ t, w ⬝ᵥ u t = 0) ∧ w ⬝ᵥ v = 0 ∧
      (∀ t i, p.panelRows f t i *ᵥ u t = 0) ∧ ∀ i, p.atTop f i *ᵥ v = 0 := by
  let A (t : ℂ) := (LinearMap.pi (fun i => (p.panelRows f t i).mulVecLin)).domRestrict (perp w)
  have g (x : perp w) : Curve (fun t => A t x) := by
    refine ⟨f.d+2,0,run_vector ?_⟩
    intro i
    exact ((p.uniform f i).map (atCol x.val)).pad (by have := depth_small i; omega)
  have bad : ∀ᶠ t in cofinite, ¬ Function.Injective (A t) := by
    apply Eventually.of_forall
    intro t j
    apply h t
    intro x a e
    exact congrArg Subtype.val (j (show A t ⟨x,a⟩ = A t 0 by rw [map_zero]; exact funext e))
  obtain ⟨u,d,v,k,n,q,e⟩ := primitive g bad
  have b := k.map (perp w).subtype
  refine ⟨_,_,d,b,fun z => n (Subtype.ext z),fun t z => q t (Subtype.ext z),
    fun t => (u t).property,v.property,fun t i => congrFun (e t) i,?_⟩
  intro i
  have a := (p.uniform f i).bilinear applyMat b
  exact a.vanishing (Eventually.of_forall fun t => congrFun (e t) i)

end Face

end Rank41.Extra

#print axioms Rank41.Extra.Face.aug_normal
