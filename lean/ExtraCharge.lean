import ExtraRestrict

/-! # The number of independent square evaluations on a set of labels -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter

open Poles
variable {r : Radial 40} {s : Split r} {b : V} {B : r.pairSpace} {J : Finset (Fin 40)}


open Minor

def screen (r : Radial 40) (b : V) (J : Finset (Fin 40)) :=
  (coordinateMap J).comp (sumQuad (sample r b))

abbrev charge (r : Radial 40) (b : V) (J : Finset (Fin 40)) :=
  finrank ℂ (panelSpace.map (screen r b J))

theorem screen_cap : charge r b J ≤ J.card :=
  (Submodule.finrank_le _).trans (by rw [finrank_pi,Fintype.card_coe])

theorem space_cap : finrank ℂ panelSpace ≤ 21 := by
  classical
  have s := finrank_span_le_card (R := ℂ) (Set.range term)
  rw [Set.toFinset_card] at s
  exact s.trans ((Fintype.card_range_le _).trans pair_card.le)

theorem charge_by_kernel {D : Submodule ℂ T}
    (h : ∀ x ∈ D, ∀ i ∈ J, r.F.left i (r.panel b x) = 0) :
    charge r b J + finrank ℂ (blends D) ≤ 21 := by
  have u : blends D ≤ panelSpace ⊓ LinearMap.ker (screen r b J) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,y,rfl⟩
    refine ⟨panel_mem _ _,LinearMap.mem_ker.mpr ?_⟩
    funext i
    change sumQuad (sample r b) (blend x y) i = 0
    rw [sumQuad_blend]
    change 2 * (read r (r.panel b x) i * _) = 0
    rw [read_at,h x hx _ i.property,zero_div,zero_mul,mul_zero]
  exact (Nat.add_le_add_left (Submodule.finrank_mono u) _).trans
    ((Twv.balance panelSpace (screen r b J)).le.trans space_cap)

theorem by_dim {D : Submodule ℂ T}
    (h : ∀ x ∈ D, ∀ i ∈ J, r.F.left i (r.panel b x) = 0) :
    (4 ≤ finrank ℂ D → charge r b J ≤ 3) ∧
    (3 ≤ finrank ℂ D → charge r b J ≤ 6) := by
  have a := charge_by_kernel h
  have k := D.finrank_le.trans dimT.le
  have d := blends_size D
  interval_cases q : finrank ℂ D <;> constructor <;> omega

theorem by_rank : (rk (incident r J b) ≤ 2 → charge r b J ≤ 3) ∧
    (rk (incident r J b) ≤ 3 → charge r b J ≤ 6) := by
  have z := by_dim (r := r) (J := J) (b := b) (D := LinearMap.ker (incident r J b))
    (fun _ h i hi => congrFun (LinearMap.mem_ker.mp h) ⟨i,hi⟩)
  have y : rk (incident r J b) + finrank ℂ (LinearMap.ker (incident r J b)) = 6 :=
    (incident r J b).finrank_range_add_finrank_ker.trans dimT
  exact ⟨fun h => z.1 (by omega),fun h => z.2 (by omega)⟩

theorem in_group (a : Trial r s) (j : J ⊆ s.block) : charge r b J ≤ 3 := by
  have u := by_dim (r := r) (J := J) (b := b) (D := LinearMap.ker (s.traceOn b))
    (fun _ h i hi => s.vanish a.g.cov h i (Finset.mem_union_right _ (j hi)))
  apply u.1
  have d := (s.trace_bound (b := b) a.circuit).trans (Nat.add_le_add (a.ready b).dim le_rfl)
  have t := (s.traceOn b).finrank_range_add_finrank_ker
  rw [dimT] at t
  unfold rk at d
  omega

end Rank41.Extra

#print axioms Rank41.Extra.by_rank
#print axioms Rank41.Extra.in_group
