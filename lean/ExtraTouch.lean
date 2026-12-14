import ExtraFaceLoss

/-! # Generic availability of the complementary row -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter

open Poles
variable {r : Radial 40} {s : Split r} {b : V} {B : r.pairSpace} {J : Finset (Fin 40)}


namespace Face
variable (p : Face s) (f : Arc s)

theorem touched (h : ∃ B : r.pairSpace, B.val *ᵥ p.v ≠ 0) :
    ∀ᶠ t in cofinite, vecMul f.b (f.u t).val ⬝ᵥ p.v ≠ 0 := by
  let L := ((dotLeft f.b).comp (atCol p.v)).comp r.pairSpace.subtype
  have z : ∃ t, L (f.u t) ≠ 0 := by
    by_contra! all
    have g : scores f.u ≤ LinearMap.ker L :=
      Submodule.span_le.mpr (by rintro _ ⟨t,rfl⟩; exact LinearMap.mem_ker.mpr (all t))
    obtain ⟨B,k⟩ := h
    apply k
    apply dot_tests
    intro x
    obtain ⟨A,e⟩ := f.onto (r.slice x B)
    have r1 : vecMul f.b A.val = vecMul x B.val := congrArg Prod.fst (congrArg Subtype.val e)
    rw [dotProduct_mulVec,← r1,← dotProduct_mulVec]
    exact g (f.span.ge Submodule.mem_top)
  obtain ⟨t,v⟩ := z
  filter_upwards [(f.curve.map L).curve.generic_ne v] with a n
  rw [← dotProduct_mulVec]
  exact n

end Face

namespace Arc
variable (f : Arc s)

def takeRow (t : ℂ) := projectRow (s.H (f.a+t • f.b) (f.u t)) f.b

theorem four_at (p : Highest (s.H f.b f.v) f.a) (v : Broad s f.b) :
    ∀ᶠ t in cofinite, 4 ≤ rk (f.takeRow t) := by
  classical
  obtain ⟨η,z⟩ := v f.v f.base f.nv
  obtain ⟨ι,fi,k,n,h⟩ := four_slots (z.trans (p η))
  let A (t : ℂ) (i : ι) := vecMul f.a (f.response t (k i))
  let u (i : ι) := vecMul f.a (f.limit (k i))
  let d (i : ι) := f.d + wt (k i)
  have m (i) : Runs (fun t => A t i) (d i) (u i) :=
    (f.response_runs (k i)).map (atRow f.a)
  obtain ⟨x,hx⟩ := leading_free (p := A) m h
  filter_upwards [regular_independence (p := A) m hx] with t ht
  let j (i : ι) : Pick := (k i,none)
  have l : Submodule.span ℂ (Set.range (f.rowChoice t ∘ j)) ≤ LinearMap.range (f.takeRow t) :=
    Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact ⟨slot (k i),rfl⟩)
  have w : LinearIndependent ℂ (f.rowChoice t ∘ j) := by
    apply LinearIndependent.of_comp ((-t) • (LinearMap.id : V →ₗ[ℂ] V))
    have e : ((-t) • (LinearMap.id : V →ₗ[ℂ] V)) ∘ (f.rowChoice t ∘ j) = A t := by
      funext i
      have a : vecMul (f.a + t • f.b) (f.response t (k i)) = 0 := f.killed _ _
      rw [add_vecMul,smul_vecMul] at a
      change (-t) • (vecMul f.b (f.response t (k i))) = _
      rw [neg_smul,← eq_neg_of_add_eq_zero_left a]
    rwa [e]
  have d := Submodule.finrank_mono l
  rw [finrank_span_eq_card w] at d
  exact Nat.le_trans n d

end Arc

end Rank41.Extra

#print axioms Rank41.Extra.Face.touched
#print axioms Rank41.Extra.Arc.four_at
