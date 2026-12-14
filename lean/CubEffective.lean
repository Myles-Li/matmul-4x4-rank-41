import CubImage

/-! # All first directions essential to one hyperplane -/

noncomputable section
namespace Rank41.Cub
open Module Matrix Rank41.Incidence
open CoefficientRankSum RectangularCompletion Restriction Pencil
open scoped Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι] {F : Square ℂ ι}
    {D H : Submodule ℂ V} {v : V} {s : Finset ι}

def directions (F : Square ℂ ι) (s : Finset ι) (v : V) : Submodule ℂ V where
  carrier := {u | ∀ i ∉ s, F.left i (vecMulVec u v) = 0}
  zero_mem' := by intro i _; rw [zero_vecMulVec,map_zero]
  add_mem' := by
    intro x y hx hy i hi
    rw [add_vecMulVec,map_add,hx _ hi,hy _ hi,add_zero]
  smul_mem' := by
    intro t x hx i hi
    rw [smul_vecMulVec,map_smul,hx _ hi,smul_zero]

theorem directions_dim (F : Square ℂ ι) (s : Finset ι) (nv : v ≠ 0) :
    finrank ℂ (other F (perp v) s) = finrank ℂ (directions F s v) := by
  obtain ⟨z,hz⟩ := normalized_dot nv
  let L := trMat.comp ((colOuter v).domRestrict (directions F s v))
  have j : Function.Injective L := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x e
    have eq : vecMulVec x.val v = 0 := transpose_injective (e.trans transpose_zero.symm)
    exact Subtype.ext ((vecMulVec_eq_zero.mp eq).resolve_right nv)
  have a : LinearMap.range L = other F (perp v) s := by
    ext M
    rw [other,isolated_iff]
    constructor
    · rintro ⟨u,rfl⟩
      refine ⟨(Restriction.off_iff _ _).mpr (fun x hx => ?_),?_⟩
      · change (vecMulVec u.val v) *ᵥ x = 0
        rw [outer_apply,show v ⬝ᵥ x = 0 from hx,zero_smul]
      intro i hi
      change F.left i (vecMulVec u.val v).transpose.transpose = 0
      rw [transpose_transpose,u.property i (Finset.mem_compl.mp hi)]
    rintro ⟨m,k⟩
    have eq : M.transpose = vecMulVec (M.transpose *ᵥ z) v := by
      apply recover_outer hz
      apply LinearMap.ext
      intro x
      exact (Restriction.off_iff _ _).mp (by rw [transpose_transpose]; exact m) _ x.property
    have b : M.transpose *ᵥ z ∈ directions F s v := by
      intro i hi
      rw [← eq]
      exact k i (Finset.mem_compl.mpr hi)
    exact ⟨⟨_,b⟩,by
      change (vecMulVec (M.transpose *ᵥ z) v).transpose = _
      rw [← eq,transpose_transpose]⟩
  rw [← a,LinearMap.finrank_range_of_inj j]

structure Essential (F : Square ℂ ι) (s : Finset ι) (v : V) : Prop where
  nz : v ≠ 0
  live : ∀ i ∈ s, ∃ u ∈ directions F s v, F.left i (vecMulVec u v) ≠ 0

omit [Fintype ι] in
theorem essential_subset (nv : v ≠ 0) (s : Finset ι) :
    ∃ j ⊆ s, Essential F j v ∧ directions F j v = directions F s v := by
  let j := s.filter fun i => ∃ u ∈ directions F s v, F.left i (vecMulVec u v) ≠ 0
  have p : j ⊆ s := Finset.filter_subset _ _
  have eq : directions F j v = directions F s v := by
    apply le_antisymm
    · intro u hu i hi
      exact hu i (fun e => hi (p e))
    intro u hu i hi
    by_cases a : i ∈ s
    · exact by_contradiction fun e => hi (Finset.mem_filter.mpr ⟨a,u,hu,e⟩)
    exact hu i a
  refine ⟨j,p,⟨nv,?_⟩,eq⟩
  rw [eq]
  exact fun _ h => (Finset.mem_filter.mp h).2

theorem Essential.bound (e : Essential F s v) (h : Correct F)
    (n : Fintype.card ι ≤ 40) (a : 2 ≤ finrank ℂ (directions F s v)) :
    3 ≤ rk (visible F (perp v) s) ∧
    rk (visible (reflect F) (ann (directions F s v)) s) +
      4 * finrank ℂ (directions F s v) + rk (visible F (perp v) s) ≤ s.card ∧
    11 ≤ s.card := by
  obtain ⟨P,l,p⟩ := subplane a
  have ctrl (i) (hi : i ∉ s) (u) (hu : u ∈ P) : F.left i (vecMulVec u v) = 0 := l hu i hi
  refine ⟨no_light_plane h n s e.nz p ctrl,?_,plane_eleven h n s e.nz p ctrl⟩
  let K := directions F s v
  let L (i : ι) := LinearMap.ker ((evalCol (F.left i) v).domRestrict K)
  obtain ⟨u,_,g⟩ := general_vector (show 0 < finrank ℂ K from Nat.lt_of_lt_of_le (by decide) a) L
  have live (i) (hi : i ∈ s) : F.left i (vecMulVec u.val v) ≠ 0 := by
    obtain ⟨x,hx,ne⟩ := e.live _ hi
    intro z
    exact ne (show (⟨x,hx⟩ : K) ∈ L i from (g i z).symm ▸ Submodule.mem_top)
  have j := slice_outputs h e.nz s (H := K) (fun _ hi _ hu => hu _ hi)
  exact (Nat.add_le_add_right (project_col_bound F s j) _).trans
    (slice_zeros h s (fun i hi => u.property i hi) live)

end Rank41.Cub

#print axioms Rank41.Cub.Essential.bound
