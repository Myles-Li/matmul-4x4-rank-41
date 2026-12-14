import ExtraCost26

/-! # No missing row is supported by a single direction of the section -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter

open Poles
variable {r : Radial 40} {s : Split r} {b : V} {B : r.pairSpace} {J : Finset (Fin 40)}


theorem vanish_on {p : Row r J} (g : r.Covered)
    (e : Eligible (entries r.A) (entries r.N)) {u : r.pairSpace}
    (h : ∀ i, p.weight i ≠ 0 → word r u i = 0) : u.val *ᵥ p.v = 0 := by
  apply dot_tests
  intro c
  obtain ⟨M,m⟩ := r.eligible_slice e p.nc c
  have test : p.C ∈ tests r (group r p.v) := by rw [← p.eq]; exact p.test
  have w := test_pairing test (g _ (r.adjust_A M) (r.adjust_N M)) u.val
  rw [pairing_swap,Row.C,pairing_outer,← mulVec_mulVec,dotProduct_mulVec,show vecMul p.c (r.adjust M) = c from m] at w
  rw [w]
  apply Finset.sum_eq_zero
  intro i _
  by_cases k : p.weight i = 0
  · exact mul_eq_zero_of_right _ k
  have a := h i k
  rw [word_at,send_apply] at a
  have b := r.active_nonzero _ (mem_group.mp i.property).1
  rw [(mul_eq_zero.mp a).resolve_left b,mul_zero,zero_mul]

namespace Arc
variable (f : Arc s)

theorem onto : Function.Surjective (r.slice f.b) := by
  let _ := Module.addCommMonoidToAddCommGroup ℂ (M := r.E)
  have e := (r.slice f.b).finrank_range_add_finrank_ker
  have a : finrank ℂ (LinearMap.ker (r.slice f.b)) = 1 := f.inf.dim
  have h := f.trial.more
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  exact le_antisymm (Submodule.finrank_le _) (by omega)

theorem cross_label (p : Row r J) {i : Fin 40}
    (n : p.weight i ≠ 0) (m : word r f.v i ≠ 0)
    (e : Eligible (entries r.A) (entries r.N)) :
    ∃ j, p.weight j ≠ 0 ∧ ∃ C, word r C i = 0 ∧ word r C j ≠ 0 := by
  have nv : f.v.val *ᵥ p.v ≠ 0 := by
    obtain ⟨l,hl⟩ := (p.along ⟨i,p.support n m⟩).factor p.nv
    intro z
    apply m
    rw [word_at,send_apply]
    exact mul_eq_zero_of_right _ ((hl _).trans (by rw [z,map_zero]))
  obtain ⟨a,u⟩ := normalized_dot nv
  obtain ⟨B,t⟩ := f.onto (r.slice a f.v)
  let c := word r B i / word r f.v i
  let C := B - c • f.v
  have h : word r C i = 0 := by
    unfold C
    rw [map_sub,map_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ m).symm
  by_contra! bad
  have z := vanish_on (p := p) f.trial.g.cov e (u := C) (fun j k => bad j k C h)
  have k : vecMul f.b C.val = vecMul a f.v.val := by
    have q : r.slice f.b C = r.slice a f.v := by
      unfold C
      rw [map_sub,map_smul,t,show r.slice f.b f.v = 0 from f.base,smul_zero,sub_zero]
    exact congrArg Prod.fst (congrArg Subtype.val q)
  rw [dotProduct_comm,dotProduct_mulVec,← k,← dotProduct_mulVec,z,dotProduct_zero] at u
  exact zero_ne_one u

end Arc

end Rank41.Extra

#print axioms Rank41.Extra.Arc.cross_label
