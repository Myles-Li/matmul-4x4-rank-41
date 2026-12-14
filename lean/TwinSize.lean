import TwinChart

/-! # The two projections after fixing a zero-score direction -/

noncomputable section
namespace Rank41.Radial
open Module Matrix Rank41.Incidence
variable {n : ℕ} (r : Radial n)


open Pencil

def RowNull (q : V) := r.score q = 0 ∧ r.scoreN q = 0

abbrev quiet (q : V) := LinearMap.ker ((atRow q).domRestrict r.U)
abbrev shared (q : V) : r.quiet q →ₗ[ℂ] r.Q := (r.firstMove q).domRestrict (r.quiet q)
abbrev shadowQ (q : V) := (LinearMap.range (r.watchMove q)).mkQ

variable {q : V}

theorem score_rows_off (a0 : r.RowNull q) {u v : V} (d : Dual r.score r.scoreN u v) (s t : V) :
    ∃ B : r.U, vecMul u B.val = s ∧ vecMul v B.val = t ∧ vecMul q B.val = 0 := by
  let a := (entries r.A).transpose *ᵥ r.x
  let b := (entries r.N).transpose *ᵥ r.x
  have va (w : V) : w ⬝ᵥ a = r.score w := (dotProduct_comm w a).trans (read_outer' _ _ _).symm
  have vb (w : V) : w ⬝ᵥ b = r.scoreN w := (dotProduct_comm w b).trans (read_outer' _ _ _).symm
  let B := vecMulVec a s + vecMulVec b t
  have byRow (w : V) : vecMul w B = r.score w • s + r.scoreN w • t := by
    rw [show B = _ + _ from rfl,vecMul_add,vecMul_vecMulVec,vecMul_vecMulVec,va,vb]
  have hb : vecMul r.y B = 0 := by
    rw [byRow,show r.score r.y = 0 from r.g.ax,show r.scoreN r.y = 0 from r.g.nx,
      zero_smul,zero_smul,add_zero]
  exact ⟨⟨B,hb⟩,by rw [byRow,d.ad,d.nd,one_smul,zero_smul,add_zero],
    by rw [byRow,d.ae,d.ne,one_smul,zero_smul,zero_add],
    by simp only [byRow,a0.1,a0.2,zero_smul,add_zero]⟩


theorem commute_quiet (a : r.RowNull q) (b : V) (B : r.quiet q) :
    r.watchMove b (r.shared q B) = r.watchMove q (r.firstMove b B.val) := by
  apply sub_eq_zero.mp
  have m : vecMul q B.val.val = 0 := B.property
  change r.watchMove b (r.firstMove q B.val) - _ = 0
  rw [watch_alternating,a.1,a.2,m,zero_smul,smul_zero,smul_zero,sub_self,map_zero]


theorem paired_rank {X Y Z : Type} [AddCommMonoid X] [AddCommMonoid Y] [AddCommMonoid Z]
    [Module ℂ X] [Module ℂ Y] [Module ℂ Z]
    [Module.Finite ℂ X] [Module.Finite ℂ Y] [Module.Finite ℂ Z]
    (H b c : X →ₗ[ℂ] Y) (D : Y →ₗ[ℂ] Z) (L : Y × Y →ₗ[ℂ] Z)
    (onto : Function.Surjective (L.comp (b.prod c)))
    (kill : ∀ x, H x = 0 → D (b x) = 0 ∧ D (c x) = 0) :
    finrank ℂ Z ≤ finrank ℂ (LinearMap.range H) + 2 * finrank ℂ (LinearMap.ker D) := by
  let : AddCommGroup X := Module.addCommMonoidToAddCommGroup ℂ
  let : AddCommGroup Y := Module.addCommMonoidToAddCommGroup ℂ
  let : AddCommGroup Z := Module.addCommMonoidToAddCommGroup ℂ
  have big : Function.Surjective (L.comp (b.prod c).range.subtype) := by
    intro x
    obtain ⟨a,rfl⟩ := onto x
    exact ⟨(b.prod c).rangeRestrict a,rfl⟩
  have p : LinearMap.range (b.domRestrict (LinearMap.ker H)) ≤ LinearMap.ker D := by
    rintro _ ⟨a,rfl⟩
    exact (kill a.val a.property).1
  have j : LinearMap.range (c.domRestrict (LinearMap.ker H)) ≤ LinearMap.ker D := by
    rintro _ ⟨a,rfl⟩
    exact (kill a.val a.property).2
  have d := (rk_prod (b.domRestrict (LinearMap.ker H)) (c.domRestrict (LinearMap.ker H))).trans
    (Nat.add_le_add (Submodule.finrank_mono p) (Submodule.finrank_mono j))
  rw [two_mul]
  exact (LinearMap.finrank_le_finrank_of_surjective big).trans
    ((rk_restrict H (b.prod c)).trans (Nat.add_le_add_left d _))


theorem quiet_onto (a : r.RowNull q) {u v : V} (d : Dual r.score r.scoreN u v) :
    Function.Surjective ((r.watchBlock u v).comp (((r.firstMove v).domRestrict
      (r.quiet q)).prod ((r.firstMove u).domRestrict (r.quiet q)))) := by
  intro x
  obtain ⟨⟨s,t⟩,rfl⟩ := r.imageJ.mkQ_surjective x
  obtain ⟨B,hu,hv,hq⟩ := r.score_rows_off a d (-t) s
  refine ⟨⟨B,hq⟩,?_⟩
  change r.watchMove u (r.firstMove v B) + -r.watchMove v (r.firstMove u B) = _
  rw [← sub_eq_add_neg,watch_alternating,d.ad,d.ae,d.nd,d.ne,one_smul,one_smul,zero_smul,
    zero_smul,hu,hv]
  congr 1
  exact Prod.ext (sub_zero _) (by simp)

theorem quiet_kill (a : r.RowNull q) (w : V) (B : r.quiet q)
    (h : r.shared q B = 0) : r.watchMove q (r.firstMove w B.val) = 0 :=
  (r.commute_quiet a w B).symm.trans (h ▸ map_zero (r.watchMove w))

theorem twin_size (g : r.Strong) (a : r.RowNull q) :
    finrank ℂ r.G ≤ finrank ℂ (LinearMap.range (r.shared q)) + 2 * finrank ℂ (LinearMap.ker (r.watchMove q)) := by
  obtain ⟨u,v,d⟩ := g.row
  let b := (r.firstMove v).domRestrict (r.quiet q)
  let c := (r.firstMove u).domRestrict (r.quiet q)
  exact paired_rank (X := ↥(r.quiet q)) (Y := r.Q) (Z := r.G) (r.shared q) b c (r.watchMove q) (r.watchBlock u v)
    (r.quiet_onto a d) (fun B k => ⟨r.quiet_kill a v B k,r.quiet_kill a u B k⟩)

theorem shadow_size (a : r.RowNull q) (w : V) :
    finrank ℂ (LinearMap.range ((r.shadowQ q).comp (r.watchMove w))) + finrank ℂ (LinearMap.range (r.shared q)) ≤ finrank ℂ r.Q := by
  let L := (r.shadowQ q).comp (r.watchMove w)
  have s : LinearMap.range (r.shared q) ≤ LinearMap.ker L := by
    rintro _ ⟨B,rfl⟩
    change r.shadowQ q (r.watchMove w (r.shared q B)) = 0
    rw [r.commute_quiet a]
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨_,rfl⟩
  exact (Nat.add_le_add_left (Submodule.finrank_mono s) _).trans_eq
    L.finrank_range_add_finrank_ker

end Rank41.Radial

#print axioms Rank41.Radial.twin_size
#print axioms Rank41.Radial.shadow_size
