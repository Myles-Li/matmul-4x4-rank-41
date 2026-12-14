import QuintWide

/-! # Four independent first readings on the support of a rank-one test -/

noncomputable section
namespace Rank41.Radial.Quint
open Module Matrix Rank41.Incidence Restriction Pencil
open CoefficientRankSum RectangularCompletion

variable {r s : Radial 40}

open Twv


open scoped Classical
def footprint (r : Radial 40) (C : Mat4) :=
  Finset.univ.filter (fun i => i ∉ r.I ∧ weight r C i ≠ 0)

theorem belongs {C : Mat4} {i} :
    i ∈ footprint r C ↔ i ∉ r.I ∧ weight r C i ≠ 0 := by simp [footprint]

theorem within {C : Mat4} {c : ℂ} (m : C ∈ r.nodes c) :
    footprint r C ⊆ r.cohort c := by
  intro i e
  obtain ⟨n,k⟩ := belongs.mp e
  exact r.cohort_mem.mpr ⟨n,(r.node_iff _ _).mp m _ n k⟩

def oneSide (r : Radial 40) (C : Mat4) :=
  (weighted r C).comp (LinearMap.inr ℂ (firstSlot r) (firstSlot r))

theorem oneSide_dot (g : r.Covered) {C : Mat4} (m : C ∈ r.firstPanel)
    (M : firstSlot r) (B : Mat4) :
    oneSide r C M ⬝ᵥ rightData r B = pairing C (M.val * B) := by
  have p := product g (0,M) m B
  simp only [Submodule.coe_zero,Matrix.zero_mul,map_zero,sub_zero] at p
  exact p

theorem oneSide_loc (g : r.Covered) (C : Mat4) :
    Located (LinearMap.range (oneSide r C)) (footprint r C) := by
  rintro _ ⟨x,rfl⟩ i h
  change weight r C i * shift r (0,x) i = 0
  by_cases e : i ∈ r.I
  · rw [(Rank41.off_iff _ _).mp (shifted_off g _) i e,mul_zero]
  rw [show weight r C i = 0 from by_contra (fun z => h (belongs.mpr ⟨e,z⟩)),zero_mul]

theorem Case.four (a : Case r s) {u v : V} (nu : u ≠ 0) (nv : v ≠ 0)
    {c : ℂ} (m : vecMulVec u v ∈ r.nodes c) :
    4 ≤ rk (oneSide r (vecMulVec u v)) := by
  let L := (atRow u).domRestrict (firstSlot r)
  have onto : Function.Surjective L := by
    intro w
    obtain ⟨M,h⟩ := r.eligible_slice a.chosen.eligible nu w
    exact ⟨⟨r.adjust M,first_iff.mpr ⟨r.adjust_A M,r.adjust_N M⟩⟩,h⟩
  have q : 4 = rk L := by rw [rk,LinearMap.range_eq_top.mpr onto,finrank_top,dimV]
  apply q.le.trans
  apply rk_mono
  intro M z
  apply dot_tests
  intro w
  obtain ⟨B,b⟩ := onto_column nv w
  have h := oneSide_dot a.front.cov (r.node_first m) M B
  rw [z,zero_dotProduct,pairing_swap,pairing_outer,← mulVec_mulVec,
    show B *ᵥ v = w from b,dotProduct_mulVec,dotProduct_comm] at h
  exact h.symm

theorem Located.size {D : Code} {I : Finset (Fin 40)} (h : Located D I) :
    finrank ℂ D ≤ I.card := by
  have j : Function.Injective ((coordinateMap I).domRestrict D) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro w m
    apply Subtype.ext
    funext i
    by_cases e : i ∈ I
    · exact congrFun m ⟨i,e⟩
    exact h _ w.property _ e
  simpa using (LinearMap.finrank_le_finrank_of_injective j)

end Rank41.Radial.Quint

#print axioms Rank41.Radial.Quint.Case.four
#print axioms Rank41.Radial.Quint.Located.size
