import PolesGuards

/-! # The labels on a fixed row and their test space -/

noncomputable section
namespace Rank41.Poles
open Module Matrix Rank41.Incidence Radial Motion Extn
variable {n : ℕ} {r : Radial n}


open Pencil Restriction CoefficientRankSum RectangularCompletion
open scoped Classical
variable {v w : V} {L : LabelRead}

theorem Along.axis (p : Along L v) (x : V) : (entries L).transpose *ᵥ x ∈ ray v := by
  apply annihilator_ray
  intro y hy
  rw [dotProduct_comm,← read_outer',p x _ hy]

theorem Along.factor (p : Along L v) (nv : v ≠ 0) :
    ∃ q : V →ₗ[ℂ] ℂ, ∀ B : Mat4, L B = q (B *ᵥ v) := by
  obtain ⟨w,hw⟩ := normalized_dot nv
  let q := L.comp (colOuter w)
  have e (x y : V) : L (vecMulVec x y) = q (vecMulVec x y *ᵥ v) := by
    have a := p x (y - (y ⬝ᵥ v) • w) (by
      rw [dotProduct_sub,dotProduct_smul,hw,smul_eq_mul,mul_one,dotProduct_comm,sub_self])
    rw [vecMulVec_sub,vecMulVec_smul,map_sub,map_smul,sub_eq_zero] at a
    rw [outer_apply,map_smul,a]
    rfl
  refine ⟨q,fun B => ?_⟩
  change L B = (q.comp (atCol v)) B
  rw [sum_columns B,map_sum,map_sum]
  exact Finset.sum_congr rfl fun i _ => e _ _

def group (r : Radial n) (v : V) :=
  Finset.univ.filter (fun i => i ∉ r.I ∧ r.F.right i ≠ 0 ∧ Along (r.F.right i) v)

theorem mem_group {i : Fin n} :
    i ∈ group r v ↔ i ∉ r.I ∧ r.F.right i ≠ 0 ∧ Along (r.F.right i) v := by
  simp only [group,Finset.mem_filter,Finset.mem_univ,true_and]

def groundSet (r : Radial n) (s : Finset (Fin n)) :=
  Finset.univ.filter (fun i => i ∈ r.I ∨ r.F.right i = 0 ∨ i ∈ s)

theorem in_ground {s : Finset (Fin n)} {i : Fin n} :
    i ∈ groundSet r s ↔ i ∈ r.I ∨ r.F.right i = 0 ∨ i ∈ s := by
  simp [groundSet]

abbrev tests (r : Radial n) (s : Finset (Fin n)) := testsOn r.F (groundSet r s)

theorem on_group {s : Finset (Fin n)} {C : Mat4} (h : C ∈ tests r s)
    {i : Fin n} (a : i ∉ r.I) (n : r.F.right i ≠ 0)
    (e : pairing (r.F.output i) C ≠ 0) : i ∈ s := by
  by_contra l
  exact e (h i (fun q => (in_ground.mp q).elim a (fun t => t.elim n l)))

theorem large_free (two : r.I.card = 2) (nv : v ≠ 0) :
    10 ≤ finrank ℂ (freeInputs r.F (groundSet r (group r v))) := by
  let L := (atCol v).prod (LinearMap.pi fun i : ↥r.I => r.F.right i)
  have inc : LinearMap.ker L ≤ freeInputs r.F (groundSet r (group r v)) := by
    intro B m i h
    have h₁ : B *ᵥ v = 0 := congrArg Prod.fst (show L B = 0 from m)
    have h₂ := congrArg Prod.snd (show L B = 0 from m)
    rcases in_ground.mp h with a|b|c
    · exact congrFun h₂ ⟨i,a⟩
    · rw [b,LinearMap.zero_apply]
    obtain ⟨q,e⟩ := (mem_group.mp c).2.2.factor nv
    rw [e,h₁,map_zero]
  have e := L.finrank_range_add_finrank_ker
  have b := (LinearMap.range L).finrank_le
  rw [finrank_prod,dimV,finrank_pi,Fintype.card_coe,two] at b
  rw [dimM] at e
  apply le_trans _ (Submodule.finrank_mono inc)
  omega

theorem tests_small (size : n ≤ 40) (two : r.I.card = 2) (nv : v ≠ 0) :
    finrank ℂ (tests r (group r v)) ≤ 1 :=
  scarce_tests r.correct (by simpa using size) _ (large_free two nv) (fun _ h => h)

end Rank41.Poles

#print axioms Rank41.Poles.Along.factor
#print axioms Rank41.Poles.tests_small

