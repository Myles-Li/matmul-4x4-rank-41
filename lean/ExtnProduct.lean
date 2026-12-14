import ExtnBlends
import ExtnTrack

/-! # A lower bound for mixed products of restricted first reads -/

noncomputable section
namespace Rank41.Extn
open Module Matrix Rank41.Incidence Radial Motion Pencil Filter
variable {n : ℕ} (r : Radial n)

variable {r} {b : V}

namespace Track
variable (k : Track r b)

def restriction (i : Fin n) := (LinearMap.proj i).comp k.code

def U := (⊤ : Submodule ℂ T).map k.code

theorem prod_rel (X : Submodule ℂ T) :
    (blends X).map (sumQuad k.restriction) ≤ X.map k.code * k.U := by
  apply Submodule.map_le_iff_le_comap.mpr
  apply Submodule.span_le.mpr
  rintro _ ⟨x,hx,y,rfl⟩
  have e : sumQuad k.restriction (blend x y) = (2:ℂ) • (k.code x * k.code y) := by
    funext i
    rw [sumQuad_blend]
    rfl
  change sumQuad k.restriction (blend x y) ∈ X.map k.code * k.U
  rw [e]
  exact Submodule.smul_mem _ _ (Submodule.mul_mem_mul ⟨_,hx,rfl⟩ ⟨y,trivial,rfl⟩)

theorem product_lower (X : Submodule ℂ T)
    (m : ∀ i ∈ visible (r.thin b), i ∉ k.J → ∀ x ∈ X, reads r b i x = 0) :
    finrank ℂ (blends X) ≤ finrank ℂ ↥(X.map k.code * k.U) + 1 := by
  let L := (sumQuad k.restriction).domRestrict (blends X)
  have sub : (LinearMap.ker L).map (blends X).subtype ≤ allRelations r b := by
    rintro _ ⟨Q,hQ,rfl⟩
    refine ⟨blends_sym _ Q.property,?_⟩
    intro i hi
    by_cases h : i ∈ k.J
    · have e : k.restriction i = reads r b i := LinearMap.ext (k.code_in h)
      rw [← e]
      exact congrFun (LinearMap.mem_ker.mp hQ) i
    exact m _ hi h _ (blends_eval (reads r b i) (fun x hx => m _ hi h x hx) Q.property)
  have t := (Submodule.finrank_mono sub).trans (k.good.unique k.flow.1)
  rw [Submodule.finrank_map_subtype_eq] at t
  have s : LinearMap.range L ≤ X.map k.code * k.U := by
    rw [show LinearMap.range L = _ from LinearMap.range_domRestrict _ _]
    exact k.prod_rel X
  have q := Submodule.finrank_mono s
  have e := LinearMap.finrank_range_add_finrank_ker (K := ℂ) (V := blends X) (V₂ := Words n) L
  omega

theorem sizeS : 3 ≤ finrank ℂ k.S ∧ finrank ℂ k.S ≤ 4 := by
  have t := k.m.free
  have z := (LinearMap.range k.m.P).finrank_add_le_finrank_add_finrank (LinearMap.range k.m.L)
  rw [LinearMap.finrank_range_of_inj t.left,LinearMap.finrank_range_of_inj t.right,dim_two] at z
  have g := LinearPencil.growth t (U := ⊤) (W := k.S) (by rw [finrank_top,dim_two]; decide)
    (fun x _ => Submodule.mem_sup_left ⟨_,rfl⟩) (fun x _ => Submodule.mem_sup_right ⟨_,rfl⟩)
  rw [finrank_top,dim_two] at g
  exact ⟨g,z⟩

theorem injS (x) (hx : x ∈ k.S) (z : k.code x = 0) : x = 0 := by
  obtain ⟨w,hw,nw⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (show r.thin b ≠ ⊥ by
    intro e
    have d := r.dim_thin k.good.normal.1
    rw [e,finrank_bot] at d
    contradiction)
  apply physical_test k.good.cov k.good.normal hw.1 nw
  intro i
  by_cases n : w i = 0
  · rw [n,mul_zero]
  by_cases h : i ∈ k.J
  · rw [← k.code_in h,z,Pi.zero_apply,zero_mul]
  rw [k.no_read ⟨_,hw,n⟩ h hx,zero_mul]

theorem projected_free : LinearPencil.Free (k.code.comp k.m.P) (k.code.comp k.m.L) := by
  have f := k.m.free
  refine ⟨(injective_iff_map_eq_zero _).mpr ?_,(injective_iff_map_eq_zero _).mpr ?_,?_⟩
  · intro x h
    exact f.left ((k.injS _ (Submodule.mem_sup_left ⟨x,rfl⟩) h).trans (map_zero _).symm)
  · intro x h
    exact f.right ((k.injS _ (Submodule.mem_sup_right ⟨x,rfl⟩) h).trans (map_zero _).symm)
  intro c x h
  apply f.apart c x
  apply sub_eq_zero.mp
  apply k.injS
  · exact k.S.sub_mem (Submodule.mem_sup_right ⟨_,rfl⟩)
      (k.S.smul_mem _ (Submodule.mem_sup_left ⟨_,rfl⟩))
  rw [map_sub,map_smul]
  exact sub_eq_zero.mpr h

end Track
end Rank41.Extn

#print axioms Rank41.Extn.Track.product_lower
