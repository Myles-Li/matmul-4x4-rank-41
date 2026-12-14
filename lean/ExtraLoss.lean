import ExtraCount

/-! # Each failure of surjectivity costs exactly one row -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter

open Poles
variable {r : Radial 40} {s : Split r} {b : V} {B : r.pairSpace} {J : Finset (Fin 40)}


structure Sample (s : Split r) (b z : V) (B : r.pairSpace) : Prop where
  trial : Trial r s
  m : B ∈ r.onPlane b
  inj : Function.Injective (s.H b B)
  free : FreeRow r.y b
  member : z ∈ domain r.y b
  openRows : RowsOpen r.F z

namespace Sample
variable {z : V} (p : Sample s b z B)
include p

theorem invisible {v : V} (h : hasRow r.F (s.mute B) v)
    {x w : V} (hx : x ∈ domain r.y b) (hw : v ⬝ᵥ w = 0)
    {i : Fin 40} (m : i ∈ s.mute B) (a : i ∉ r.I) :
    r.F.right i (vecMulVec x w) = 0 := by
  obtain ⟨nv,C,hC,u,rfl⟩ := h
  have pair := s.H_row p.trial.g.cov p.trial.ready p.m
  obtain ⟨t,e⟩ := full_block (domain_dim r.g.toFrame.right_ne p.free) p.inj
    (fun t y => ⟨hitsY (pair t).1 y,hitsY (pair t).2 y⟩) nv
    (s.lost_row p.trial.g.cov p.m hC u) _ (outer_columns hx w)
    (by rw [outer_apply,dotProduct_comm,hw,zero_smul])
  have k := congrFun (s.H_eq p.trial.g.cov p.m t) i
  obtain ⟨j,o⟩ := Finset.mem_sdiff.mp m
  rw [e,Pi.add_apply,Pi.smul_apply,not_ne_iff.mp (mt (s.in_block i).mpr o),
    smul_zero,add_zero,shot_apply,send_apply,send_apply,zero_read j a,mul_zero] at k
  exact (mul_eq_zero.mp k).resolve_left (r.active_nonzero _ a)

theorem fixed (m : hasRow r.F (s.mute B) (rowChoice r.F (s.mute B)))
    {i : Fin 40} (hi : i ∈ s.mute B) (ai : i ∉ r.I) :
    Along (r.F.right i) (rowChoice r.F (s.mute B)) := by
  let j := (s.mute B,i)
  have a : z ∈ guards r.F j := fun w hw => p.invisible m p.member hw hi ai
  exact fun x => show x ∈ guards r.F j from (p.openRows j a).symm ▸ Submodule.mem_top

theorem loss (bad : ¬Function.Surjective (s.Z B)) :
    rk (s.Z B) + 1 = finrank ℂ s.Result ∧
    ∃ J : Finset (Fin 40), ∃ q : Row r J, q.C ∈ s.lost B := by
  obtain ⟨C,hC,nC⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (mt (s.onto_iff B).mpr bad)
  have m := rowChoice_spec (show C ∈ testsOn r.F (s.mute B) from hC) nC
  have u : s.lost B ≤ tests r (group r (rowChoice r.F (s.mute B))) := by
    intro D h i hi
    apply h
    intro e
    apply hi
    rw [in_ground]
    by_cases b : i ∈ r.I
    · exact Or.inl b
    by_cases n : r.F.right i = 0
    · exact Or.inr (Or.inl n)
    exact Or.inr (Or.inr (mem_group.mpr ⟨b,n,p.fixed m e b⟩))
  have l := (Submodule.finrank_mono u).trans (tests_small (by decide) p.trial.two m.1)
  have d := Submodule.finrank_mono ((Submodule.span_singleton_le_iff_mem _ _).mpr hC)
  rw [finrank_span_singleton nC] at d
  obtain ⟨c,nc,eq⟩ := test_outer (u hC) p.trial.g.cov m.1 nC
  refine ⟨?_,_,⟨_,c,m.1,nc,rfl,eq ▸ u hC⟩,show vecMulVec c _ ∈ s.lost B from eq ▸ hC⟩
  rw [← le_antisymm l d]
  exact s.loss_count _

end Sample

end Rank41.Extra

#print axioms Rank41.Extra.Sample.loss
