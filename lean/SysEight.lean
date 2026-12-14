import SysSeven

/-! # Costs at eight and nine dimensions inside a three-coordinate rectangle -/

noncomputable section
namespace Rank41.Restriction
open Module Matrix Rank41.Incidence
open CoefficientRankSum RectangularCompletion Pencil
open scoped Classical

variable {ι κ : Type} [Fintype ι] [Fintype κ]
    {F : Square ℂ ι} {G : Square ℂ κ} {D H : Submodule ℂ V}
    {T : Submodule ℂ Mat4} {x y z w a b : V}


theorem wide_corner (c : CorrectOn G T) (d : finrank ℂ D = 3)
    (col : T ≤ columnsIn D) (t : 8 ≤ finrank ℂ T) (n : Fintype.card κ ≤ 23) :
    ∃ H : Submodule ℂ V, 2 ≤ finrank ℂ H ∧
      ∀ v ∈ H, ∀ z ∈ D, vecMulVec z v ∈ T := by
  have h := three_pool c d col (by omega) n
  have low := output_floor G
  rw [h] at low
  have : Nontrivial D := Module.finrank_pos_iff.mp (by rw [d]; decide)
  obtain ⟨u,nu⟩ := exists_ne (0 : D)
  obtain ⟨a,na,k⟩ := ordinary (mask G D T) u nu
  let x := a.val
  have nx : x ≠ 0 := fun e => na (Subtype.ext e)
  have f := fiber_bound G D T c col a.property nx
  rw [d,h] at f
  let H := fiber T x
  have dim : 2 ≤ finrank ℂ H :=
    (show ∀ m r : ℕ, 8 ≤ m → m+3 ≤ 3*3+r → 2 ≤ r by intros; omega) _ _ t f
  refine ⟨H,dim,?_⟩
  intro v hv z hz
  let R (i : κ) := LinearMap.ker (((G.right i).comp (rowOuter x)).domRestrict H)
  let Q := (fiber T z).comap H.subtype
  obtain ⟨w,nw,o⟩ := general_vector ((show 0 < 2 by decide).trans_le dim)
    (Sum.elim R (fun _ : Unit => Q))
  have p : Point G D T x w.val := by
    refine ⟨a.property,nx,w.property,fun e => nw (Subtype.ext e),?_,?_⟩
    · intro q hq i hi
      have j : R i = ⊤ := o (.inl i) hi
      exact (show (⟨q,hq⟩ : H) ∈ R i from j.symm ▸ Submodule.mem_top)
    intro r hr
    let s := {i | G.right i (vecMulVec x w.val) = 0}
    have b : mask G D T s a w.val = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr ⟨w.property,fun _ h => h⟩
    obtain ⟨b₁,hb⟩ := k s _ b ⟨r,hr⟩
    have e : (silent G T s).mkQ (vecMulVec r w.val - vecMulVec x b₁) = 0 := by
      rw [map_sub,sub_eq_zero]
      exact hb.symm
    exact ⟨b₁,(Submodule.Quotient.mk_eq_zero _).mp e⟩
  have cost := p.budget c
  rw [d] at cost
  have bound : rk (obstacle G x w.val) ≤ 3 := by omega
  have full : Q = ⊤ := o (.inr ()) (fixed_row p c d dim bound z hz)
  exact (show (⟨_,hv⟩ : H) ∈ Q from full.symm ▸ Submodule.mem_top)

theorem eight_cost (c : CorrectOn G T) (d : finrank ℂ D = 3) (col : T ≤ columnsIn D)
    (t : 8 ≤ finrank ℂ T) : 24 ≤ Fintype.card κ := by
  by_contra! bad
  obtain ⟨H,q,f⟩ := wide_corner c d col t (by omega)
  obtain ⟨a,ha,na⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show H ≠ ⊥ from fun h => by rw [h,finrank_bot] at q; omega)
  obtain ⟨b,hb,nb⟩ := away q na
  let P := ray a ⊔ ray b
  have lo := Submodule.finrank_lt_finrank_of_lt (show ray a < P from
    lt_of_le_of_ne le_sup_left (fun e => nb (e.ge (Submodule.mem_sup_right (in_ray b)))))
  rw [show finrank ℂ (ray a) = 1 from finrank_span_singleton na] at lo
  have dp : finrank ℂ P = 2 := le_antisymm (dim_plane a b) lo
  let R := T.map trMat
  have bnd : R ≤ rowsIn D := by
    rintro _ ⟨M,hM,rfl⟩ v
    change vecMul v M.transpose ∈ D
    rw [vecMul_transpose]
    exact col hM v
  have u := block_bound (carrier R) D R (all_columns R) bnd
  rw [d,show finrank ℂ R = _ from tr_dim T] at u
  have w (y) (hy : y ∈ H) : 3 ≤ finrank ℂ (fiber R y) := by
    have l : D ≤ fiber R y := by
      intro z hz
      exact ⟨_,f y hy z hz,tr_outer _ _⟩
    exact d.ge.trans (Submodule.finrank_mono l)
  have high : finrank ℂ P < finrank ℂ (carrier R) := dp.trans_lt
    ((show ∀ k : ℕ, 8 ≤ 3*k → 2 < k by intros; omega) _ (t.trans u))
  obtain ⟨r,j,k⟩ := plane_then_four (flip_input c) dp high
  have l := k.2.2.2.1 ((Nat.add_le_add (w _ ha) (w _ hb)).trans (section_size R na nb))
  omega

theorem nine_cost (c : CorrectOn G T) (d : finrank ℂ D = 3) (col : T ≤ columnsIn D)
    (t : 9 ≤ finrank ℂ T) : 25 ≤ Fintype.card κ := by
  have low := eight_cost c d col (by omega)
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp ((by decide : 0 < 24).trans_le low)
  obtain ⟨s,U,h,l,b,e⟩ := restrict_one c i
  have w := eight_cost h d (l.trans col)
    ((show ∀ u v : ℕ, 9 ≤ u → u ≤ v+1 → 8 ≤ v by intros; omega) _ _ t b)
  rw [Fintype.card_coe] at w
  omega

end Rank41.Restriction

#print axioms Rank41.Restriction.eight_cost
#print axioms Rank41.Restriction.nine_cost
