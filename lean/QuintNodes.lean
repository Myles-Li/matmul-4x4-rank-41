import QuintPanel

/-! # At most two independent tests on a single diagonal group -/

noncomputable section
namespace Rank41.Radial.Quint
open Module Matrix Rank41.Incidence Restriction Pencil
open CoefficientRankSum RectangularCompletion

variable {r s : Radial 40}

namespace Case
variable (a : Case r s)
include a


theorem plane : finrank ℂ (ann r.W) = 2 :=
  Nat.add_left_cancel (n := 2) (by
    have l := ann_dim r.W
    rwa [a.counts.1] at l)

theorem group_size (c : ℂ) : finrank ℂ (r.nodes c) ≤ 2 := by
  let D := ann (shadow r.F (r.groupAt c))
  let J := ann r.W
  let U := columnsIn D ⊓ rowsIn J
  have col : r.nodes c ≤ columnsIn D := by
    intro C h v
    apply ann_iff.mpr
    intro x m
    rw [dotProduct_comm,dotProduct_mulVec,show vecMul x C = 0 from m C h,zero_dotProduct]
  have l : r.nodes c ≤ U :=
    le_inf col (fun _ m => a.side (Submodule.mem_sup_left (r.node_first m)))
  have upper := block_bound D J U inf_le_left inf_le_right
  have h := (r.moving_node a.chosen.smooth a.broad c).big r.correct
  have e := ann_dim (shadow r.F (r.groupAt c))
  change _ + finrank ℂ D = 4 at e
  have d : finrank ℂ J = 2 := a.plane
  rw [d] at upper
  have k := Submodule.finrank_mono l
  by_contra! bad
  have v : finrank ℂ D = 2 := by omega
  have g := Submodule.finrank_sup_add_finrank_inf_eq D (perp s.y)
  have z := (D ⊔ perp s.y : Submodule ℂ V).finrank_le
  rw [dimV] at z
  rw [perp_dim s.g.toFrame.right_ne] at g
  obtain ⟨x,hx,nx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show D ⊓ perp s.y ≠ ⊥ by intro q;rw [q,finrank_bot] at g;omega)
  let Y := J.map (rowOuter x)
  have i : Function.Injective ((rowOuter x).domRestrict J) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro w hw
    exact Subtype.ext ((vecMulVec_eq_zero.mp hw).resolve_left nx)
  have y : finrank ℂ Y = 2 := by
    unfold Y
    rw [← LinearMap.range_domRestrict,LinearMap.finrank_range_of_inj i,d]
  have p : Y ≤ U := by
    rintro _ ⟨w,m,rfl⟩
    exact ⟨outer_columns hx.1 _,outer_rows _ m⟩
  have b := Submodule.finrank_mono (sup_le l p)
  have w := Submodule.finrank_sup_add_finrank_inf_eq (r.nodes c) Y
  rw [y] at w
  obtain ⟨C,⟨t,u⟩,n⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show r.nodes c ⊓ Y ≠ ⊥ by intro q;rw [q,finrank_bot] at w;omega)
  obtain ⟨j,_,rfl⟩ := u
  exact Bnd.no_node a.toMirror a.chosen a.other a.broad (z := ⟨x,hx.2⟩) (u := j)
    nx (fun q => n (by rw [q,map_zero])) c t

end Case

end Rank41.Radial.Quint

#print axioms Rank41.Radial.Quint.Case.group_size
