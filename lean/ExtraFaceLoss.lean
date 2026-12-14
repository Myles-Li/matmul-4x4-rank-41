import ExtraRefined

/-! # The radial zero case cannot lose a row at any parameter -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter

open Poles
variable {r : Radial 40} {s : Split r} {b : V} {B : r.pairSpace} {J : Finset (Fin 40)}


namespace Face
variable (p : Face s)

theorem low_v (t : Trial r s) (e : Eligible (entries r.A) (entries r.N))
    (m : B ∈ r.onPlane b) (f : FreeRow r.y b) (y : B.val *ᵥ p.v = 0) :
    rk ((atCol p.v).comp (s.H b B)) ≤ 1 := by
  have j : rk ((dotLeft p.c).comp head) ≤ 1 :=
    (LinearMap.range _).finrank_le.trans (finrank_self ℂ).le
  apply le_trans _ j
  apply rk_mono
  intro x h
  have a := p.narrow t e m f (p.pointed (b := b) t e x h)
  have l : s.H b B (slot 4) = B.val := by
    change s.body (send r.F (r.panel b (slot 4)) B.val) = _
    rw [panel_four,s.original (r.pair_rows (r.mate_eq B)).1]
  rw [aim_at,map_sub,map_smul,l,sub_mulVec,smul_mulVec,y,smul_zero,sub_zero] at a
  exact a

theorem lost_v (t : Trial r s) (e : Eligible (entries r.A) (entries r.N))
    (m : B ∈ r.onPlane b) (f : FreeRow r.y b) (y : B.val *ᵥ p.v = 0)
    (inj : Function.Injective (s.H b B)) {q : Row r J} (h : q.C ∈ s.lost B) :
    p.v ∈ ray q.v := by
  by_contra bad
  obtain ⟨w,j,k⟩ := independent_test bad
  obtain ⟨c,a⟩ := normalized_dot q.nc
  have z (x : T) : s.H b B x *ᵥ q.v = 0 := by
    have u := s.lost_row t.g.cov m h c x
    rwa [Row.C,vecMul_vecMulVec,dotProduct_comm c q.c,a,one_smul] at u
  have row := s.H_row t.g.cov t.ready m
  have d := domain_dim (r := r) r.g.toFrame.right_ne f
  have sub : domain r.y b ≤ LinearMap.range ((atCol p.v).comp (s.H b B)) := by
    intro l ml
    obtain ⟨x,hx⟩ := Poles.full_block d inj
      (fun x y => ⟨hitsY (row x).1 y,hitsY (row x).2 y⟩) q.nv z _
      (outer_columns ml w) (by rw [outer_apply,j,zero_smul])
    refine ⟨x,?_⟩
    change s.H b B x *ᵥ p.v = l
    rw [hx,outer_apply,k,one_smul]
  have a := (Submodule.finrank_mono sub).trans (p.low_v t e m f y)
  rw [d] at a
  contradiction

theorem no_due (f : Arc s) (fp : Outside (flatWall r.F) r.y)
    (fq : Outside (fillWall r.F) r.y) (e : Eligible (entries r.A) (entries r.N))
    (a : Peak r f.b) (y : ∀ B : r.pairSpace, B.val *ᵥ p.v = 0) : f.due = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro J k
  obtain ⟨q,t,h⟩ := f.due_iff.mp k
  obtain ⟨c,v⟩ := Submodule.mem_span_singleton.mp (p.lost_v f.trial e (f.finite t)
    (f.line.free_at t) (y _) (f.stable fp fq t) h)
  have nc : c ≠ 0 := fun j => p.nv (by rw [← v,j,zero_smul])
  have z := y f.v
  rw [← v,mulVec_smul] at z
  have u := (smul_eq_zero.mp z).resolve_left nc
  obtain ⟨i,n,x⟩ := f.label h (f.full fp fq a)
  obtain ⟨l,hl⟩ := (q.along ⟨i,q.support n x⟩).factor q.nv
  apply x
  rw [word_at,send_apply]
  exact mul_eq_zero_of_right _ ((hl _).trans (by rw [u,map_zero]))

end Face

end Rank41.Extra

#print axioms Rank41.Extra.Face.no_due
