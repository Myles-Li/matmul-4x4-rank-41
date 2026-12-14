import SysMotion

/-! # A seven-dimensional input on a hyperplane costs twenty-two products -/

noncomputable section
namespace Rank41.Restriction
open Module Matrix Rank41.Incidence
open CoefficientRankSum RectangularCompletion Pencil
open scoped Classical

variable {ι κ : Type} [Fintype ι] [Fintype κ]
    {F : Square ℂ ι} {G : Square ℂ κ} {D H : Submodule ℂ V}
    {T : Submodule ℂ Mat4} {x y z w a b : V}


theorem plane_width (hx : x ∈ fiber T z) (nx : x ≠ 0) (hw : w ∈ fiber T z)
    (nw : w ∉ ray x) : 2 ≤ finrank ℂ (fiber T z) := by
  have l := Submodule.finrank_lt_finrank_of_lt (show ray x < fiber T z from
    lt_of_le_of_ne ((Submodule.span_singleton_le_iff_mem _ _).mpr hx)
      (fun e => nw (e.ge hw)))
  rw [show finrank ℂ (ray x) = 1 from finrank_span_singleton nx] at l
  exact l

theorem extra_width (d : finrank ℂ D = 3) (e : finrank ℂ H = 3)
    (col : T ≤ columnsIn D) (row : T ≤ rowsIn H) (t : 7 ≤ finrank ℂ T)
    (nx : x ≠ 0) (ny : y ≠ 0) (line : ∀ z ∈ D, vecMulVec z y ∈ T) :
    ∃ z : V, z ∉ ray x ∧ 2 ≤ finrank ℂ (fiber T z) := by
  let U := columnsIn D ⊓ rowsIn H
  let L := T.mkQ.domRestrict U
  have low : T ≤ (LinearMap.ker L).map U.subtype := fun B hb =>
    ⟨⟨_,col hb,row hb⟩,(Submodule.Quotient.mk_eq_zero _).mpr hb,rfl⟩
  have l := Submodule.finrank_mono low
  rw [Submodule.finrank_map_subtype_eq] at l
  have u := block_bound D H U inf_le_left inf_le_right
  rw [d,e] at u
  have k := L.finrank_range_add_finrank_ker
  obtain ⟨f,hf⟩ := normalized_dot nx
  let P := D ⊓ perp f
  have r : 2 ≤ finrank ℂ P := by
    have h := off_dim D f (fun q => by rw [q,dotProduct_zero] at hf; exact zero_ne_one hf)
    unfold P
    omega
  have ex (z : P) (n : z ≠ 0) : z.val ∉ ray x := by
    intro hx
    obtain ⟨a,h⟩ := Submodule.mem_span_singleton.mp hx
    have b : f ⬝ᵥ z.val = 0 := z.property.2
    rw [← h,dotProduct_smul,dotProduct_comm,hf,smul_eq_mul,mul_one] at b
    exact n (Subtype.ext (by rw [← h,b,zero_smul]; rfl))
  let A (v : H) : P →ₗ[ℂ] LinearMap.range L :=
    L.rangeRestrict.comp (((colOuter v.val).domRestrict P).codRestrict U
      (fun z => ⟨outer_columns z.property.1 _,outer_rows _ v.property⟩))
  obtain ⟨a,ha,na⟩ := away (U := H) (by omega) ny
  obtain ⟨b,hb,nb⟩ : ∃ b ∈ H, b ∉ ray y ⊔ ray a := by
    by_contra! bad
    have q := (Submodule.finrank_mono (show H ≤ ray y ⊔ ray a from bad)).trans (dim_plane y a)
    omega
  rcases singular_member (A ⟨a,ha⟩) (A ⟨b,hb⟩) (by omega) (by omega) with
    ⟨z,n,h⟩ | ⟨μ,z,n,h⟩
  · exact ⟨z.val,ex _ n,plane_width (line _ z.property.1) ny
      ((mem_fiber T).mpr ((Submodule.Quotient.mk_eq_zero T).mp
        (show T.mkQ (vecMulVec z.val a) = 0 from congrArg Subtype.val h))) na⟩
  refine ⟨z.val,ex _ n,plane_width (line _ z.property.1) ny (w := b - μ • a) ?_ ?_⟩
  · rw [mem_fiber,← Submodule.Quotient.mk_eq_zero T,vecMulVec_sub,vecMulVec_smul]
    change T.mkQ (vecMulVec z.val b - μ • vecMulVec z.val a) = 0
    rw [map_sub,map_smul,sub_eq_zero]
    exact congrArg Subtype.val h
  intro h
  apply nb
  have v := Submodule.add_mem (ray y ⊔ ray a) (Submodule.mem_sup_left h)
    (Submodule.mem_sup_right ((ray a).smul_mem μ (in_ray a)))
  rwa [sub_add_cancel] at v

theorem plane_then_four (c : CorrectOn G T) (d : finrank ℂ D = 2)
    (e : finrank ℂ D < finrank ℂ (carrier T)) :
    ∃ r : ℕ, r+4 = Fintype.card κ ∧ Table (finrank ℂ (sectionAt T D)) r := by
  obtain ⟨q,B,b,aq,nq⟩ := extra_column e
  have g : CorrectOn G (sectionAt T D) := fun M m => c M m.1
  have kill (a : V) (Y : Mat4) (m : Y ∈ sectionAt T D) : colOuter q a * Y = 0 := by
    have a' : (vecMulVec a q).transpose ∈ columnsIn (ann D) := by
      change trMat (vecMulVec a q) ∈ columnsIn (ann D)
      rw [tr_outer]
      exact outer_columns aq a
    exact annihilate_columns D (vecMulVec a q) ((off_iff _ _).mp a') Y m.2
  have sep (v : V) (s : ∀ i, G.left i (colOuter q v) = 0) : v = 0 := by
    have z : send G (colOuter q v) B = 0 := by funext i; rw [send_apply,s,zero_mul]; rfl
    have a : out G (send G (colOuter q v) B) = vecMulVec v q * B := c B b _
    rw [z,map_zero,vecMulVec_mul,eq_comm,vecMulVec_eq_zero] at a
    exact a.resolve_right nq
  obtain ⟨r,R,m,cr,_⟩ := cancel g _ kill sep
  have a := (plane_costs cr d inf_le_right).1
  rw [Fintype.card_fin] at a
  rw [dimV] at m
  exact ⟨r,m,a⟩

theorem tr_col (row : T ≤ rowsIn H) : T.map trMat ≤ columnsIn H := by
  rintro _ ⟨B,hB,rfl⟩ v
  change B.transpose *ᵥ v ∈ H
  rw [mulVec_transpose]
  exact row hB v

theorem seven_cost (c : CorrectOn G T) (d : finrank ℂ D = 3) (col : T ≤ columnsIn D)
    (t : 7 ≤ finrank ℂ T) : 22 ≤ Fintype.card κ := by
  by_contra! bad
  have h := three_pool c d col t (by omega)
  have u := pool_contains G T c
  obtain ⟨y,ny,line⟩ := seven_line c d col t (by omega)
  obtain ⟨x,nx,lin⟩ := seven_line (flip_input c) h (tr_col u) (by rw [tr_dim]; exact t) (by omega)
  have width : 3 ≤ finrank ℂ (fiber T x) := by
    rw [← h]
    apply Submodule.finrank_mono
    intro z hz
    obtain ⟨B,b,e⟩ := lin z hz
    have eq := congrArg trMat e
    rw [tr_outer] at eq
    change B.transpose.transpose = _ at eq
    rw [transpose_transpose] at eq
    exact (mem_fiber T).mpr (eq ▸ b)
  obtain ⟨z,nz,w⟩ := extra_width d h col u t nx ny line
  have k : D ≤ carrier T := fun v hv => outer_in_carrier ny (line _ hv)
  have a := Submodule.finrank_mono k
  have dp := (two_carrier (T := ⊤) (z := x) (w := z)
    (outer_in_carrier ny (Submodule.mem_top : vecMulVec x y ∈ (⊤ : Submodule ℂ Mat4)))
    (outer_in_carrier ny (Submodule.mem_top : vecMulVec z y ∈ (⊤ : Submodule ℂ Mat4))) nx nz).1
  obtain ⟨r,f,b⟩ := plane_then_four c dp (dp.trans_lt ((by decide : 2 < 3).trans_le (d.ge.trans a)))
  have j := b.2.2.1 ((Nat.add_le_add width w).trans (section_size T nx nz))
  omega

end Rank41.Restriction

#print axioms Rank41.Restriction.seven_cost
