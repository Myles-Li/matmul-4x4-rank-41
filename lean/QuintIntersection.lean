import QuintReturn

/-! # The overlap and its diagonal translate fit independently in the three groups -/

noncomputable section
namespace Rank41.Radial.Quint
open Module Matrix Rank41.Incidence Restriction Pencil
open CoefficientRankSum RectangularCompletion

variable {r s : Radial 40}

open Twv


theorem overlap (o : Outside (tripleWalls r.F) r.y) {f : Fin 3 → ℂ}
    (h : Function.Injective f) {D : Code} (l : Located D (band r f)) (w : Invariant r D) :
    2 * finrank ℂ (records r ⊓ D : Code) ≤ finrank ℂ D ∧
    (finrank ℂ D ≤ 2 * finrank ℂ (records r ⊓ D : Code) → D ≤ relations r) := by
  let K := records r ⊓ D
  let T := r.scale r.P
  have none {x : Words 40} (m : x ∈ K) (t : T x ∈ records r) : x = 0 := by
    obtain ⟨B,_,e⟩ := m.1
    obtain ⟨M,_,j⟩ := t
    subst x
    rw [no_return o h j (l _ m.2),map_zero]
  have inj : Function.Injective (T.domRestrict K) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x e
    apply Subtype.ext
    exact none x.property (show T x.val ∈ records r from
      (show T x.val = 0 from e).symm ▸ (records r).zero_mem)
  have z : K ⊓ K.map T = ⊥ := by
    apply bot_unique
    rintro _ ⟨m,x,n,rfl⟩
    rw [none n m.1,map_zero]
    exact Submodule.zero_mem _
  have k := Submodule.finrank_sup_add_finrank_inf_eq K (K.map T)
  rw [z,finrank_bot,add_zero,← LinearMap.range_domRestrict,LinearMap.finrank_range_of_inj inj,
    ← two_mul,LinearMap.range_domRestrict] at k
  have p : K ⊔ K.map T ≤ D := by
    refine sup_le inf_le_right ?_
    rintro _ ⟨x,m,rfl⟩
    exact w _ m.2
  refine ⟨k.ge.trans (Submodule.finrank_mono p),fun u => ?_⟩
  have eq := Submodule.eq_of_le_of_finrank_le p (u.trans k.ge)
  exact eq.ge.trans (sup_le (inf_le_left.trans contains)
    ((Submodule.map_mono (show K ≤ records r from inf_le_left)).trans shifted))

end Rank41.Radial.Quint

#print axioms Rank41.Radial.Quint.overlap
