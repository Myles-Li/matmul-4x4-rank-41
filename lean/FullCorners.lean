import ThirdColumn

/-! # A full three-by-two corner inside a space with four active rows -/

noncomputable section
namespace Rank41.Restriction
open Module Matrix Rank41.Incidence

open CoefficientRankSum RectangularCompletion


variable {ι : Type} [Fintype ι] {G : Square ℂ ι} {D : Submodule ℂ V}
    {T : Submodule ℂ Mat4} {x y : V}

theorem eight_pivots (c : CorrectOn G T) (d : finrank ℂ D = 2)
    (f : carrier T = ⊤) (q : 6 ≤ finrank ℂ (sectionAt T D)) :
    28 ≤ Fintype.card ι := by
  let H := columnsIn (ann D)
  let u := trMat.domRestrict H
  have kill (a : H) (B : Mat4) (b : B ∈ sectionAt T D) : u a * B = 0 :=
    inner_zero a.property b.2
  have sep (a : H) (z : ∀ i, G.left i (u a) = 0) : a = 0 := by
    have p : carrier T ≤ LinearMap.ker (applyMat (u a)) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨B,b,v,rfl⟩
      have s : send G (u a) B = 0 := by funext i; simp [z i]
      have t : out G (send G (u a) B) = u a * B := c _ b _
      rw [s,map_zero] at t
      change u a *ᵥ B *ᵥ v = 0
      rw [mulVec_mulVec,← t,zero_mulVec]
    have r : u a = 0 := by
      apply applyMat_inj
      rw [map_zero]
      apply LinearMap.ext
      exact fun v => p (by rw [f]; trivial)
    exact Subtype.ext (Matrix.transpose_injective (r.trans Matrix.transpose_zero.symm))
  obtain ⟨r,F,m,h,_⟩ := cancel (T := sectionAt T D)
    (fun _ l => c _ l.1) u kill sep
  have l := (plane_costs h d inf_le_right).1.2.2.2.1 q
  have a := ann_dim D
  rw [Fintype.card_fin] at l
  unfold H at m
  rw [columns_dim] at m
  omega

theorem tr_dim (T : Submodule ℂ Mat4) :
    finrank ℂ (T.map trMat) = finrank ℂ T := by
  rw [← LinearMap.range_domRestrict]
  exact LinearMap.finrank_range_of_inj (show Function.Injective (trMat.domRestrict T) from
    fun _ _ e => Subtype.ext (transpose_injective e))

theorem corner_cost (c : CorrectOn G T) (d : finrank ℂ D = 3) (col : T ≤ columnsIn D)
    (t : 10 ≤ finrank ℂ T) (f : 2 ≤ finrank ℂ (fiber T x))
    (m : ∀ y ∈ fiber T x, ∀ z ∈ D, vecMulVec z y ∈ T) :
    28 ≤ Fintype.card ι := by
  obtain ⟨a,ha,na⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show fiber T x ≠ ⊥ from fun h => by rw [h,finrank_bot] at f; omega)
  obtain ⟨b,hb,nb⟩ := away f na
  let P := Pencil.ray a ⊔ Pencil.ray b
  have hi := Submodule.finrank_lt_finrank_of_lt (show Pencil.ray a < P from
    lt_of_le_of_ne le_sup_left (fun e => nb (e.ge (Submodule.mem_sup_right (Pencil.in_ray b)))))
  rw [show finrank ℂ (Pencil.ray a) = 1 from finrank_span_singleton na] at hi
  have dp : finrank ℂ P = 2 := le_antisymm (Pencil.dim_plane a b) hi
  let R := T.map trMat
  have bnd : R ≤ rowsIn D := by
    rintro _ ⟨M,hM,rfl⟩ v
    change vecMul v M.transpose ∈ D
    rw [vecMul_transpose]
    exact col hM v
  have full : carrier R = ⊤ := by
    have s := block_bound (carrier R) D R (all_columns R) bnd
    rw [d,show finrank ℂ R = _ from tr_dim T] at s
    have w := (carrier R).finrank_le
    rw [dimV] at w
    apply Submodule.eq_top_of_finrank_eq
    rw [dimV]
    exact (show ∀ q j : ℕ, 10 ≤ q → q ≤ 3*j → j ≤ 4 → j = 4 by intros; omega) _ _ t s w
  have u (y) (hy : y ∈ fiber T x) : 3 ≤ finrank ℂ (fiber R y) := by
    have l : D ≤ fiber R y := by
      intro z hz
      exact ⟨_,m y hy z hz,Pencil.tr_outer _ _⟩
    exact d.ge.trans (Submodule.finrank_mono l)
  exact eight_pivots (flip_input c) dp full
    ((Nat.add_le_add (u _ ha) (u _ hb)).trans (section_size R na nb))

end Rank41.Restriction

#print axioms Rank41.Restriction.eight_pivots
