import NoLightPlane
import Carrier

/-! # A seven-dimensional family of invisible inputs leaves at most one output test -/

noncomputable section
namespace Rank41.Restriction
open Module Matrix Rank41.Incidence

open CoefficientRankSum RectangularCompletion


variable {ι : Type} [Fintype ι] {F : Square ℂ ι} {D H : Submodule ℂ V}

open Pencil Motion

def spin (F : Square ℂ ι) := reflect (reflect F).transpose

theorem spin_correct (h : Correct F) : Correct (spin F) :=
  reflect_correct _ (transpose_correct (reflect_correct _ h))

omit [Fintype ι] in
theorem spin_right (F : Square ℂ ι) (i : ι) (B : Mat4) :
    (spin F).right i B.transpose = F.right i B := by
  change pairing (entries (F.right i)).transpose B.transpose = _
  conv_rhs => rw [← pairing_entries (F.right i)]
  change ∑ k, ∑ j, (entries (F.right i)) j k * B j k =
    ∑ k, ∑ j, (entries (F.right i)) k j * B k j
  rw [Finset.sum_comm]

theorem subplane (d : 2 ≤ finrank ℂ H) :
    ∃ P : Submodule ℂ V, P ≤ H ∧ finrank ℂ P = 2 := by
  obtain ⟨a,ha,na⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show H ≠ ⊥ from fun h => by rw [h,finrank_bot] at d; omega)
  obtain ⟨b,hb,nb⟩ := away d na
  let P := ray a ⊔ ray b
  have hi := Submodule.finrank_lt_finrank_of_lt (show ray a < P from
    lt_of_le_of_ne le_sup_left (fun e => nb (e.ge (Submodule.mem_sup_right (in_ray b)))))
  rw [show finrank ℂ (ray a) = 1 from finrank_span_singleton na] at hi
  exact ⟨P,sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr ha)
    ((Submodule.span_singleton_le_iff_mem _ _).mpr hb),le_antisymm (dim_plane a b) hi⟩

variable [DecidableEq ι]

theorem scarce_tests (h : Correct F) (n : Fintype.card ι ≤ 40) (s : Finset ι)
    (a : 10 ≤ finrank ℂ (freeInputs F s)) {T : Submodule ℂ Mat4}
    (z : ∀ C ∈ T, ∀ i ∉ s, pairing (F.output i) C = 0) : finrank ℂ T ≤ 1 := by
  by_contra! bad
  let G := spin F
  let U := freeInputs G s
  have b : 10 ≤ finrank ℂ U := by
    have l : (freeInputs F s).map trMat ≤ U := by
      rintro _ ⟨B,hB,rfl⟩ i hi
      exact (spin_right F i B).trans (hB i hi)
    exact a.trans ((tr_dim _).ge.trans (Submodule.finrank_mono l))
  let D := ground G s
  have c : 3 ≤ finrank ℂ D := by
    have k : finrank ℂ U ≤ 4 * finrank ℂ D :=
      (Submodule.finrank_mono (all_columns U)).trans (columns_dim D).le
    omega
  have kills (C) (hC : C ∈ T) : ∀ v ∈ D, C *ᵥ v = 0 :=
    (off_iff _ _).mp (kill_ground G s (spin_correct h) (z C hC))
  have nn : ann D ≠ ⊥ := by
    intro e
    have f := ann_dim D
    rw [e,finrank_bot,add_zero] at f
    have dt := Submodule.eq_of_le_of_finrank_le (show D ≤ ⊤ from le_top)
      (by rw [finrank_top,dimV]; exact f.ge)
    obtain ⟨C,hC,nC⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (show T ≠ ⊥ from fun q => by rw [q,finrank_bot] at bad; omega)
    exact nC (applyMat_inj (by
      rw [map_zero]
      exact LinearMap.ext fun v => kills C hC v (by rw [dt]; trivial)))
  obtain ⟨v,hv,nv⟩ := Submodule.exists_mem_ne_zero_of_ne_bot nn
  have eq : D = perp v := Submodule.eq_of_le_of_finrank_le
    (fun _ hx => ann_iff.mp hv _ hx) (by rw [perp_dim nv]; exact c)
  obtain ⟨w,hw⟩ := normalized_dot nv
  have e (C) (m : C ∈ T) : C = vecMulVec (C *ᵥ w) v := by
    apply recover_outer hw
    exact LinearMap.ext fun x => kills C m _ (eq.ge x.property)
  let L := (atCol w).domRestrict T
  have j : Function.Injective L := by
    intro C B u
    apply Subtype.ext
    rw [e _ C.property,e _ B.property,show C.val *ᵥ w = B.val *ᵥ w from u]
  obtain ⟨P,l,dp⟩ := subplane (H := LinearMap.range L) (by
    rw [LinearMap.finrank_range_of_inj j]; exact bad)
  have active (i) (ni : i ∉ s) (u) (hu : u ∈ P) : G.left i (vecMulVec u v) = 0 := by
    obtain ⟨C,rfl⟩ := l hu
    rw [show vecMulVec (L C) v = C.val from (e _ C.property).symm]
    exact z _ C.property _ ni
  have bound := no_light_plane (spin_correct h) n s nv dp active
  have q := isolated_dim G D s
  rw [show isolated G D s = U from iso_ground G s,eq,perp_dim nv] at q
  exact (show ∀ a b : ℕ, 3 ≤ a → 10 ≤ b → a + b = 4 * 3 → False by intros; omega) _ _ bound b q

end Rank41.Restriction

#print axioms Rank41.Restriction.scarce_tests
