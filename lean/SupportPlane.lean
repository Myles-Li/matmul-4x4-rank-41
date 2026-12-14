import MovingMask

/-! # Eleven necessary terms conflict with the moving support bound -/

noncomputable section
namespace Rank41.Restriction
open Module Matrix Rank41.Incidence

open CoefficientRankSum RectangularCompletion


variable {ι : Type} [Fintype ι] {F : Square ℂ ι} {D H : Submodule ℂ V}

theorem plane_eleven [DecidableEq ι] (h : Correct F) (n : Fintype.card ι ≤ 40) (s : Finset ι)
    {v : V} (nv : v ≠ 0) (p : finrank ℂ H = 2)
    (supp : ∀ i ∉ s, ∀ u ∈ H, F.left i (vecMulVec u v) = 0) :
    11 ≤ s.card := by
  classical
  let t := s.filter (fun i => ∃ u ∈ H, F.left i (vecMulVec u v) ≠ 0)
  have ts : t ⊆ s := Finset.filter_subset _ _
  have ctrl (i) (hi : i ∉ t) (u) (hu : u ∈ H) : F.left i (vecMulVec u v) = 0 := by
    by_cases a : i ∈ s
    · exact by_contradiction fun e => hi (Finset.mem_filter.mpr ⟨a,u,hu,e⟩)
    exact supp i a u hu
  let L (i : ι) := LinearMap.ker ((evalCol (F.left i) v).domRestrict H)
  obtain ⟨u,_,g⟩ := general_vector (show 0 < finrank ℂ H by omega) L
  have live (i) (hi : i ∈ t) : F.left i (vecMulVec u.val v) ≠ 0 := by
    obtain ⟨x,hx,ne⟩ := (Finset.mem_filter.mp hi).2
    intro z
    exact ne (show (⟨x,hx⟩ : H) ∈ L i from (g i z).symm ▸ Submodule.mem_top)
  have a := slice_outputs h nv t ctrl
  have b := slice_zeros h t (fun i hi => ctrl i hi _ u.property) live
  have l := Submodule.finrank_mono a
  rw [columns_dim,p] at l
  have m := no_light_plane h n t nv p ctrl
  exact le_trans ((show ∀ a b c : ℕ, 8 ≤ a → 3 ≤ b → a+b ≤ c → 11 ≤ c
    by intros; omega) _ _ _ l m b) (Finset.card_le_card ts)

open Radial
variable {n : ℕ} {G : Square ℂ (Fin n)} {s : Finset (Fin n)} {y u : V}

theorem Moving.few (t : Moving G s u y) (h : Correct G) (size : n ≤ 40)
    (d : finrank ℂ (shadow G s) = 2) : s.card ≤ 10 := by
  by_contra! high
  obtain ⟨c,l,a⟩ := Finset.exists_subset_card_eq (show 11 ≤ s.card from high)
  have b := ann_dim (shadow G s)
  have m : finrank ℂ (ann (shadow G s)) = 2 := by omega
  have k := project_plane (transpose_correct (reflect_correct G h)) (by simpa) m c a.ge (by omega)
  rw [ann_ann] at k
  exact absurd (k.trans ((smaller_mask l _ _).trans (t.thin h d))) (by decide)

theorem Moving.no_plane (t : Moving G s u y) (h : Correct G) (size : n ≤ 40)
    (p : finrank ℂ H = 2) {v : V} (nv : v ≠ 0)
    (span : ∀ a ∈ H, vecMulVec a v ∈ testsOn G s) : False := by
  have m : shadow G s ≤ ann H := by
    intro z hz
    apply ann_iff.mpr
    intro a ha
    have b := hz _ (span a ha)
    rw [vecMul_vecMulVec] at b
    exact (smul_eq_zero.mp b).resolve_right nv
  have d := ann_dim H
  have e : finrank ℂ (ann H) = 2 := by omega
  have l := le_antisymm ((Submodule.finrank_mono m).trans e.le) (t.big h)
  have a := t.few h size l
  have b := plane_eleven (spin_correct h) (by simpa) s nv p (fun i hi x hx =>
    span x hx i hi)
  omega

end Rank41.Restriction

#print axioms Rank41.Restriction.Moving.no_plane
