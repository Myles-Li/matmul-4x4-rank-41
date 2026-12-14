import MinorSpread
import PolesFew

/-! # At least ten coincident restrictions force broad column data -/

noncomputable section
namespace Rank41.Minor
open Module Matrix Rank41.Incidence

open Radial Motion Filter

open Pencil Restriction CoefficientRankSum RectangularCompletion
variable {F : Square ℂ (Fin 40)} {D : Submodule ℂ V} {s : Finset (Fin 40)} {z y : V}


open Poles
theorem tiny_plane (c : Correct F) (d : finrank ℂ D = 2)
    (m : ∀ a, LinearMap.range (Cub.reads F s a) ≤ LinearMap.range (Cub.reads F s z))
    (e : z ∈ D) (l : rk (Cub.reads F s z) ≤ 3) : s.card ≤ 9 :=
  spread c d l m (restricted _ e)

theorem broad_columns (c : Correct F) (nz : z ≠ 0) (d : rk (Cub.reads F s z) = 2)
    (m : 10 ≤ s.card) : Wide (Cub.reads F s) := by
  intro U hu
  by_contra! low
  by_cases h : ∀ a, LinearMap.range (Cub.reads F s a) ≤ LinearMap.range (Cub.reads F s z)
  · obtain ⟨w,_,hw⟩ := away (U := ⊤) (by rw [finrank_top,dimV]; decide) nz
    have x := dim_plane z w
    have e := Submodule.finrank_lt_finrank_of_lt (show ray z < ray z ⊔ ray w from
      lt_of_le_of_ne le_sup_left (fun t => hw (t.ge (Submodule.mem_sup_right (in_ray w)))))
    rw [show finrank ℂ (ray z) = 1 from finrank_span_singleton nz] at e
    have t := tiny_plane c (le_antisymm x e) h (Submodule.mem_sup_left (in_ray z)) (by omega)
    omega
  push Not at h
  obtain ⟨w,hw⟩ := h
  have n : w ∉ ray z := by
    rintro p
    obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp p
    apply hw
    rintro _ ⟨v,rfl⟩
    exact ⟨t • v,by rw [map_smul,map_smul,LinearMap.smul_apply]⟩
  let A := Cub.reads F s
  let G := LinearMap.range (A z)
  let R := G ⊔ LinearMap.range (A w)
  have a : G < R := lt_of_le_of_ne le_sup_left (fun t => hw (le_sup_right.trans t.ge))
  have b := Submodule.finrank_lt_finrank_of_lt a
  change finrank ℂ G = 2 at d
  have u : R = U := Submodule.eq_of_le_of_finrank_le (sup_le (hu _) (hu _)) (by omega)
  have e := Submodule.finrank_lt_finrank_of_lt (show ray z < ray z ⊔ ray w from
    lt_of_le_of_ne le_sup_left (fun t => n (t.ge (Submodule.mem_sup_right (in_ray w)))))
  rw [show finrank ℂ (ray z) = 1 from finrank_span_singleton nz] at e
  apply (show ¬ s.card ≤ 9 by omega)
  apply spread c (le_antisymm (dim_plane z w) e) (Nat.le_of_lt_succ low) hu
  rw [← u]
  exact sup_le (restricted _ (Submodule.mem_sup_left (in_ray z)))
    (restricted _ (Submodule.mem_sup_right (in_ray w)))

theorem uniform_price (c : Correct F) (d : rk (Cub.reads F s z) = 2)
    (k : ∀ a, LinearMap.ker (Cub.reads F s z) ≤ LinearMap.ker (Cub.reads F s a)) :
    s.card ≤ 8 := by
  let K := LinearMap.ker (Cub.reads F s z)
  have p : rk (Cub.reads F s z) + finrank ℂ K = 4 :=
    (Cub.reads F s z).finrank_range_add_finrank_ker.trans dimV
  have t := ann_dim K
  apply plane_cap (spin F).transpose (ann K) (transpose_correct (spin_correct c)) (by simp)
    _ (by omega)
  intro i hi
  rw [first_entries,show (spin F).transpose.left i = F.right i from LinearMap.ext (spin_right F i)]
  rintro _ ⟨x,rfl⟩
  apply ann_iff.mpr
  intro v hv
  rw [mulVecLin_apply,← read_outer']
  exact test_zero.mp (k x hv) _ hi


def walls (F : Square ℂ (Fin 40)) (s : Finset (Fin 40)) := wall (Cub.reads F s)

theorem two_price (c : Correct F) (p : Sharp F z) (nz : z ≠ 0)
    (o : Outside (walls F) y) (d : finrank ℂ D = 2)
    (sub : D ≤ perp y) (m : z ∈ D)
    (e : ∃ U : Submodule ℂ (Words 40), finrank ℂ U ≤ 2 ∧
        ∀ a ∈ D, LinearMap.range (Cub.reads F s a) ≤ U) : s.card ≤ 9 := by
  obtain ⟨U,du,k⟩ := e
  have a := k z m
  have x := (Submodule.finrank_mono a).trans du
  rcases x.eq_or_lt with r|r
  · by_contra! large
    have eq := Submodule.eq_of_le_of_finrank_le a (du.trans r.ge)
    have v := broad (p s) r (broad_columns c nz r large) (o s) d sub
      (fun b hb => (k b hb).trans eq.ge)
    exact (by decide : ¬ 10 ≤ 8) (Nat.le_trans large (uniform_price c r v))
  exact column_few c (by decide) p (Nat.le_of_lt_succ r)

end Rank41.Minor

#print axioms Rank41.Minor.two_price
#print axioms Rank41.Minor.broad_columns
#print axioms Rank41.Minor.uniform_price
