import PolesCap

/-! # At the initial parameter the output spans sixteen dimensions -/

noncomputable section
namespace Rank41.Poles
open Module Matrix Rank41.Incidence Radial Motion Extn
variable {n : ℕ} {r : Radial n}


open Pencil Restriction
open scoped Classical
variable {u : r.pairSpace} {b z : V}

theorem off_part (u : r.pairSpace) (w : Words n) :
    w * word r u ∈ supportedOff (hidden r u) :=
  (off_iff _ _).mpr fun i hi => by rw [Pi.mul_apply,hidden_iff.mp hi,mul_zero]

theorem hidden_bound (p : Contact r b u) (h : r.Mobile b) :
    (hidden r u).card + rk (syn r u) + 21 ≤ n := by
  have m : LinearMap.range (syn r u) ≤
      LinearMap.range ((out r.F).domRestrict (supportedOff (hidden r u))) := by
    rintro _ ⟨w,rfl⟩
    exact ⟨⟨_,off_part u w⟩,(syn_eq u w).symm⟩
  let U := fun i => squares r b i * word r u
  have l : Submodule.span ℂ (Set.range U) ≤ outKer r.F (hidden r u) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    rw [SetLike.mem_coe,outKer_mem]
    exact ⟨p.square_zero _ _,(off_iff _ _).mp (off_part _ _)⟩
  have d : 21 ≤ finrank ℂ (outKer r.F (hidden r u)) :=
    ((finrank_span_eq_card (p.visible_independent h)).trans pair_card).ge.trans
      (Submodule.finrank_mono l)
  have e := off_bound r.F (hidden r u)
  rw [Fintype.card_fin] at e
  exact (Nat.add_le_add (Nat.add_le_add_left (Submodule.finrank_mono m) _) d).trans e.le

theorem inactive_hidden (u : r.pairSpace) : r.I ⊆ hidden r u := by
  intro i hi
  rw [hidden_iff,word_at,send_apply,r.silent _ hi,zero_mul]

theorem Row.hidden_all {s : Finset (Fin n)} (q : Row r s)
    (p : Contact r b u) (m : q.C ∈ testsOn r.F (hidden r u)) :
    s ⊆ hidden r u := by
  obtain ⟨x,hx⟩ := normalized_dot q.nc
  have k := p.missing_row m x (slot 4)
  have e : r.physical b u (slot 4) = u.val := by
    apply r.xinj
    rw [(physical_at p.physical _).2,shot_apply,panel_four]
  rw [e,Row.C,vecMul_vecMulVec,dotProduct_comm x q.c,hx,one_smul] at k
  intro i hi
  obtain ⟨f,t⟩ := (q.along ⟨i,hi⟩).factor q.nv
  rw [hidden_iff,word_at,send_apply,t,k,map_zero,mul_zero]

theorem Family.surj {r : Radial 40} (f : Family r) (two : r.I.card = 2)
    (e : Eligible (entries r.A) (entries r.N)) (o : RowsOpen r.F f.z) :
    Function.Surjective (syn r f.v) := by
  by_contra bad
  obtain ⟨k,v,c,nv,nc,h,m⟩ := f.inf.loss (by decide) two o ⟨f.line.yz,f.line.bz⟩ bad
  let q : Row r (group r v) := ⟨v,c,nv,nc,rfl,h⟩
  have l := q.four f.inf.cov e
  have s := Finset.card_le_card (Finset.union_subset (inactive_hidden _) (q.hidden_all f.inf m))
  have d : Disjoint r.I (group r v) :=
    Finset.disjoint_left.mpr fun _ i j => (mem_group.mp j).1 i
  rw [Finset.card_union_of_disjoint d,two] at s
  have j := hidden_bound f.inf f.line.mobile
  omega

end Rank41.Poles

#print axioms Rank41.Poles.hidden_bound
#print axioms Rank41.Poles.Family.surj

