import TwvLight

/-! # A plane transverse to every small support -/

noncomputable section
namespace Rank41.Twv
open Module Matrix Rank41.Incidence Rank41.Radial
open Pencil Restriction CoefficientRankSum RectangularCompletion

variable {r : Radial 40} {D : Submodule ℂ V}


open Filter Topology

structure Saving (r : Radial 40) (x y : V) : Prop where
  full : Pencil.Full (evalRow r.A x) (evalRow r.N x)
  away : y ∉ ray x
  clear : ∀ S : Finset (Fin 40), S.card ≤ 8 → ∀ M ∈ columnsIn (ray x ⊔ ray y),
    (∀ i ∉ S, r.F.left i M = 0) → M = 0

theorem no_return {x y v : V} {H : Submodule ℂ V} (a : x ∉ H) (b : y ∉ H ⊔ ray x)
    (m : v ∈ ray x ⊔ ray y) (k : v ∈ H) : v = 0 := by
  obtain ⟨u,p,w,q,rfl⟩ := Submodule.mem_sup.mp m
  obtain ⟨d,rfl⟩ := Submodule.mem_span_singleton.mp p
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp q
  have z : c = 0 := by
    by_contra nc
    apply b
    apply ((H ⊔ ray x : Submodule ℂ V).smul_mem_iff nc).mp
    exact ((H ⊔ ray x : Submodule ℂ V).add_mem_iff_right
      (Submodule.mem_sup_right ((ray x).smul_mem _ (in_ray x)))).mp (Submodule.mem_sup_left k)
  rw [z,zero_smul,add_zero] at k ⊢
  by_cases nd : d = 0
  · rw [nd,zero_smul]
  exact (a ((H.smul_mem_iff nd).mp k)).elim

theorem saving_exists (g : r.Strong) : ∃ x y, Saving r x y := by
  let I := {S : Finset (Fin 40) // S.card ≤ 8}
  let H (i : I) := localCols r i.val
  have l (i) : finrank ℂ (H i) ≤ 2 := local_bound r i.property
  have n (i) : H i ≠ ⊤ := by
    intro e
    have d := l i
    rw [e,finrank_top,dimV] at d
    contradiction
  obtain ⟨x,u,p⟩ := avoid_family H n (P := fun x => Pencil.Full (evalRow r.A x) (evalRow r.N x))
    r.x (fun v => Pencil.Full.along (F := fun t => evalRow r.A (step r.x v t))
      (G := fun t => evalRow r.N (step r.x v t)) (by simpa using g.row)
      (fun _ => cont_outer _ (cont_step _ _) continuous_const)
      (fun _ => cont_outer _ (cont_step _ _) continuous_const))
  have ne (i) : H i ⊔ ray x ≠ ⊤ := by
    intro e
    have d := ((H i).finrank_add_le_finrank_add_finrank (ray x)).trans
      (Nat.add_le_add (l i) (dim_ray x))
    rw [e,finrank_top,dimV] at d
    contradiction
  obtain ⟨y,q⟩ := Submodule.exists_forall_notMem_of_forall_ne_top _ ne
  refine ⟨x,y,u,fun h => q ⟨∅,by simp⟩ (Submodule.mem_sup_right h),?_⟩
  intro S h M m z
  apply Matrix.mulVec_injective
  funext v
  rw [zero_mulVec]
  exact no_return (p ⟨S,h⟩) (q _) (m v) (local_mem z v)

namespace Saving
variable {x y : V} (g : Saving r x y)

include g in
theorem plane_dim : finrank ℂ (ray x ⊔ ray y : Submodule ℂ V) = 2 := by
  have nx : x ≠ 0 := by
    obtain ⟨d,e,h⟩ := g.full
    intro z
    have a : r.A (vecMulVec x d) = 1 := h.ad
    rw [z,zero_vecMulVec,map_zero] at a
    exact zero_ne_one a
  have l : ray x < ray x ⊔ ray y := lt_of_le_of_ne le_sup_left
    (fun h => g.away (sup_eq_left.mp h.symm (in_ray y)))
  have u := Submodule.finrank_lt_finrank_of_lt l
  rw [show finrank ℂ (ray x) = 1 from finrank_span_singleton nx] at u
  exact le_antisymm (dim_plane x y) u

end Saving

end Rank41.Twv

#print axioms Rank41.Twv.saving_exists
#print axioms Rank41.Twv.Saving.plane_dim
