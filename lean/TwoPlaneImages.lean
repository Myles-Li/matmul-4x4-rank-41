import ImageDomain

/-! # At most two rank-two images in a full pencil -/

noncomputable section
namespace Rank41.Pencil
open Module Matrix Rank41.Incidence

open Filter Topology

open CoefficientRankSum RectangularCompletion


variable {A N : Mat4} {a b c : ℂ}

theorem split_images (ne : b ≠ a) :
    cols A ⊔ cols N ≤ cols (N - a • A) ⊔ cols (N - b • A) := by
  let U := cols (N - a • A) ⊔ cols (N - b • A)
  have l (x) : (N - a • A) *ᵥ x ∈ U := Submodule.mem_sup_left (cols_mem _ _)
  have m (x) : (N - b • A) *ᵥ x ∈ U := Submodule.mem_sup_right (cols_mem _ _)
  have f (x) : A *ᵥ x ∈ U := by
    have h := U.sub_mem (l x) (m x)
    rw [sub_mulVec,sub_mulVec,smul_mulVec,smul_mulVec,sub_sub_sub_cancel_left,← sub_smul] at h
    exact (U.smul_mem_iff (sub_ne_zero.mpr ne)).mp h
  apply sup_le
  · rintro _ ⟨x,rfl⟩
    exact f x
  rintro _ ⟨x,rfl⟩
  have t := U.add_mem (l x) (U.smul_mem a (f x))
  rwa [sub_mulVec,smul_mulVec,sub_add_cancel] at t

theorem two_image_values (d : 3 ≤ A.rank) (full : cols A ⊔ cols N = ⊤)
    (ne : b ≠ a) (h : (N - a • A).rank ≤ 2) (k : (N - b • A).rank ≤ 2)
    (m : (N - c • A).rank ≤ 2) : c = a ∨ c = b := by
  have e := Submodule.finrank_sup_add_finrank_inf_eq (cols (N-a • A)) (cols (N-b • A))
  rw [top_unique (full.ge.trans (split_images (A := A) (N := N) ne)),finrank_top,dimV,dimCols,dimCols] at e
  have f : cols (N-a • A) ⊓ cols (N-b • A) = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
  have l : ¬ LinearMap.ker (N-c • A).mulVecLin ≤ LinearMap.ker A.mulVecLin := by
    intro sub
    have z := Submodule.finrank_mono sub
    have p := ker_dim A
    have q := ker_dim (N-c • A)
    omega
  obtain ⟨x,hx,nx⟩ := SetLike.not_le_iff_exists.mp l
  have v : N *ᵥ x = c • (A *ᵥ x) := by
    change (N - c • A) *ᵥ x = 0 at hx
    rw [sub_mulVec,smul_mulVec,sub_eq_zero] at hx
    exact hx
  have j (t : ℂ) (nt : c ≠ t) : A *ᵥ x ∈ cols (N - t • A) := by
    have w := cols_mem (N - t • A) x
    rw [sub_mulVec,smul_mulVec,v,← sub_smul] at w
    exact (Submodule.smul_mem_iff _ (sub_ne_zero.mpr nt)).mp w
  by_contra! bad
  have g : A *ᵥ x ∈ cols (N-a • A) ⊓ cols (N-b • A) := ⟨j _ bad.1,j _ bad.2⟩
  rw [f,Submodule.mem_bot] at g
  exact nx g

theorem two_members (d : 3 ≤ A.rank) (full : cols A ⊔ cols N = ⊤)
    (lo : ∀ t : ℂ, 2 ≤ (N - t • A).rank) :
    (∀ c : ℂ, 2 < (N-c • A).rank) ∨
    ∃ a b : ℂ, (N-a • A).rank = 2 ∧ (N-b • A).rank = 2 ∧
      ∀ c : ℂ, (N-c • A).rank ≤ 2 → c = a ∨ c = b := by
  by_cases p : ∃ t : ℂ, (N-t • A).rank ≤ 2
  · obtain ⟨a,h⟩ := p
    right
    by_cases q : ∃ b : ℂ, (N-b • A).rank ≤ 2 ∧ b ≠ a
    · obtain ⟨b,g,n⟩ := q
      exact ⟨a,b,le_antisymm h (lo _),le_antisymm g (lo _),fun _ m => two_image_values d full n h g m⟩
    exact ⟨a,a,le_antisymm h (lo _),le_antisymm h (lo _),
      fun c m => Or.inl (Classical.byContradiction fun n => q ⟨c,m,n⟩)⟩
  exact Or.inl fun c => not_le.mp fun e => p ⟨c,e⟩

end Rank41.Pencil

#print axioms Rank41.Pencil.two_members
