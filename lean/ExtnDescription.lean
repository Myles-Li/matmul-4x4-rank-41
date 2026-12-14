import ExtnIncidence

/-! # The equations for a moving radial plane -/

noncomputable section
namespace Rank41.Extn
open Module Matrix Rank41.Incidence

open Radial Motion Pencil Filter Topology
variable {n : ℕ} {r : Radial n} {b : V}


def model (r : Radial n) (y b : V) : Grid n →ₗ[ℂ] Check n :=
  let j : RadIndex n := (r.i,r.j,r.I)
  static r.F j + weighted r.F j y + lastCheck b

def firstGrid (n : ℕ) : Grid n →ₗ[ℂ] Words n := LinearMap.fst _ _ _

abbrev solutions (r : Radial n) (y b : V) := (LinearMap.ker (model r y b)).map (firstGrid n)

def Describes (r : Radial n) (y b : V) (z : Grid n) :=
    z.1 ∈ active r ∧
    (∀ s i, i ∉ r.I →
      r.F.left i (vecMulVec (coordinate s) y) * z.1 i =
        r.F.right i (z.2.2.2 s) + r.A (vecMulVec (coordinate s) y) * z.2.1 i +
          r.N (vecMulVec (coordinate s) y) * z.2.2.1 i) ∧
    (∀ s, vecMul y (z.2.2.2 s) = 0) ∧ (∀ s, vecMul b (z.2.2.2 s) = 0)

theorem model_iff {y : V} {z : Grid n} : z ∈ LinearMap.ker (model r y b) ↔ Describes r y b z := by
  have m : model r y b z = (
      fun i => if i ∈ r.I then z.1 i else 0,
      (fun s i => if i ∈ r.I then 0 else -r.F.right i (z.2.2.2 s) +
        (r.F.left i (vecMulVec (coordinate s) y) * z.1 i -
        r.A (vecMulVec (coordinate s) y) * z.2.1 i -
        r.N (vecMulVec (coordinate s) y) * z.2.2.1 i)),
      fun s => vecMul y (z.2.2.2 s),fun s => vecMul b (z.2.2.2 s)) := by
    simp [model,static,weighted,varying,lastCheck,Radial.A,Radial.N,Prod.ext_iff,funext_iff]
    intro s i;split <;> simp_all
  rw [LinearMap.mem_ker,m]
  simp only [Prod.ext_iff,Prod.fst_zero,Prod.snd_zero]
  constructor
  · rintro ⟨a,c,e⟩
    have k := e
    refine ⟨fun i hi => ?_,fun s i hi => ?_,fun s => congrFun k.1 s,fun s => congrFun k.2 s⟩
    · simpa [hi] using congrFun a i
    have j := congrFun (congrFun c s) i
    simp only [if_neg hi,Pi.zero_apply] at j
    linear_combination j
  rintro ⟨a,c,e,f⟩
  refine ⟨funext fun i => ?_,funext fun s => funext fun i => ?_,funext e,funext f⟩
  · split
    · exact a _ ‹_›
    rfl
  rw [Pi.zero_apply,Pi.zero_apply]
  split
  · rfl
  linear_combination c s i ‹_›

end Rank41.Extn

#print axioms Rank41.Extn.model_iff
