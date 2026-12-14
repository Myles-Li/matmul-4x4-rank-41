import InnerColumns
import InnerRestriction

/-! # Eliminating unused second directions after a support restriction -/

noncomputable section
namespace Rank41
open Module Matrix Rank41.Incidence

open CoefficientRankSum RectangularCompletion


variable {ι : Type} [Fintype ι] (F : Square ℂ ι) (D : Submodule ℂ V) (s : Finset ι)
  {k : ℕ}

def visible : columnsIn D →ₗ[ℂ] (↥s → ℂ) :=
  LinearMap.pi fun i => (F.right i).domRestrict (columnsIn D)

def isolated := (LinearMap.ker (visible F D s)).map (columnsIn D).subtype

omit [Fintype ι] in
theorem isolated_iff (B : Mat4) : B ∈ isolated F D s ↔
    B ∈ columnsIn D ∧ ∀ i ∈ s, F.right i B = 0 := by
  constructor
  · rintro ⟨b,hb,rfl⟩
    exact ⟨b.property, fun i hi => congrFun (show visible F D s b = 0 from hb) ⟨i,hi⟩⟩
  · rintro ⟨m,h⟩
    exact ⟨⟨B,m⟩,LinearMap.mem_ker.mpr (funext fun i => h i i.property),rfl⟩

omit [Fintype ι] in
theorem isolated_dim :
    rk (visible F D s) + finrank ℂ (isolated F D s) = 4 * finrank ℂ D := by
  rw [isolated,Submodule.finrank_map_subtype_eq,rk,
    LinearMap.finrank_range_add_finrank_ker,columns_dim]

def Minimum (k b : ℕ) : Prop :=
  ∀ (r : ℕ) (G : Formula ℂ 4 k 4 (Fin r)), (∀ A B, G.eval A B = A * B) → b ≤ r

theorem min_one : Minimum 1 16 := by
  intro r G h
  have a := (all_rank_sums G h).1
  have b : ∑ i, (first G i).rank ≤ ∑ _ : Fin r, (1 : ℕ) :=
    Finset.sum_le_sum fun i _ => by simpa using (first G i).rank_le_card_width
  simpa using a.trans b

theorem min_two : Minimum 2 26 :=
  fun _ G h => RectangularRank26.length_at_least_26 G h

theorem support_deletion (h : Correct F) (supp : ∀ i ∉ s, rowSpace (first F i) ≤ D)
    (hk : k + finrank ℂ D = 4) {b : ℕ} (bound : Minimum k b) :
    b + rk (visible F D s) ≤ s.card := by
  obtain ⟨L,J,prod,off⟩ := matrix_kernel_section D hk
  let P : InputPair ℂ 4 k 4 4 := InputPair.ofRetraction L J prod
  let W := visible F D s
  have sr : Function.Surjective W.rangeRestrict := fun v => by
    obtain ⟨u,hu⟩ := v.property
    exact ⟨u,Subtype.ext hu⟩
  obtain ⟨a,ha⟩ := W.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr sr)
  let f := (columnsIn D).subtype.comp a
  have sep (v) (z : ∀ i, (retain F s).right i (f v) = 0) : v = 0 := by
    have t : W.rangeRestrict (a v) = v := LinearMap.congr_fun ha v
    rw [← t]
    exact Subtype.ext (funext z)
  obtain ⟨r,G,C,hr,hG⟩ := substitute_right (retain F s) P.left P.right f sep
  have ex (A B) : G.eval A B = A * B := by
    rw [hG,retain_eval F h]
    · change (A * L) * (J * B + (a (C B)).val) = _
      rw [Matrix.mul_add,Matrix.mul_assoc,← Matrix.mul_assoc L,prod,Matrix.one_mul,
        Matrix.mul_assoc,annihilate_columns D L off _ (a (C B)).property,
        Matrix.mul_zero,add_zero]
    · exact fun i hi => Or.inl (vanish_read F (supp i hi) L off A)
  rw [Fintype.card_coe] at hr
  exact (Nat.add_le_add_right (bound r G ex) _).trans hr.le

end Rank41

#print axioms Rank41.support_deletion
#print axioms Rank41.min_two
