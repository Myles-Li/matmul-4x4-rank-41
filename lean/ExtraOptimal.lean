import ExtraSelectThree

/-! # Maintaining the maximal row projection along the line -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter

open Poles
variable {r : Radial 40} {s : Split r} {b : V} {B : r.pairSpace} {J : Finset (Fin 40)}


namespace Face
variable (p : Face s)

def Optimal (b a : V) :=
  ∃ B ∈ r.onPlane b, B ≠ 0 ∧ 3 ≤ rk (p.projectCore b B a)

theorem optimal_open (h : p.Three b) : ∃ W, General W ∧ ∀ a, W a → p.Optimal b a := by
  obtain ⟨_,B,m,n,c,d⟩ := h
  exact ⟨_,rank_general (fun _ : Unit => p.projectCore b B),
    fun _ u => ⟨B,m,n,d.trans (u () c)⟩⟩

theorem offers_three (f : Arc s) (q : p.Optimal f.b f.a) :
    ∀ᶠ t in cofinite, 3 ≤ rk (p.projectCore (f.a+t • f.b) (f.u t) f.b) := by
  classical
  obtain ⟨B,m,n,u⟩ := q
  rw [p.invariant f.inf.dim m n f.base f.nv f.a] at u
  obtain ⟨ι,fi,k,n,h⟩ := p.independent_three u
  let A (t : ℂ) (i : ι) := vecMul f.a (p.panelRows f t (k i))
  let v (i : ι) := vecMul f.a (p.atTop f (k i))
  let d (i : ι) := f.d + depth (k i)
  have l (i) : Runs (fun t => A t i) (d i) (v i) :=
    (p.uniform f (k i)).map (atRow f.a)
  obtain ⟨x,hx⟩ := leading_free (p := A) l h
  filter_upwards [regular_independence (p := A) l hx] with t ht
  apply p.three_of_ind (k := k) n
  let R (i : ι) := vecMul f.b (p.panelRows f t (k i))
  change LinearIndependent ℂ R
  apply LinearIndependent.of_comp ((-t) • (LinearMap.id : V →ₗ[ℂ] V))
  have e : ((-t) • (LinearMap.id : V →ₗ[ℂ] V)) ∘ R = A t := by
    funext i
    have a : vecMul (f.a + t • f.b) (p.panelRows f t (k i)) = 0 := f.killed _ _
    rw [add_vecMul,smul_vecMul] at a
    change (-t) • (vecMul f.b (p.panelRows f t (k i))) = _
    rw [neg_smul,← eq_neg_of_add_eq_zero_left a]
  rwa [e]

end Face

end Rank41.Extra

#print axioms Rank41.Extra.Face.offers_three
