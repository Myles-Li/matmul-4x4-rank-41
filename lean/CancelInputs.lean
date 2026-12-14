import InnerDuality
import ReadSubstitution

/-! # Cancelling inputs while retaining a subset of the original output matrices -/

noncomputable section
namespace Rank41.Restriction
open Module Matrix Rank41.Incidence

open CoefficientRankSum RectangularCompletion


variable {ι : Type} [Fintype ι] {F : Square ℂ ι} {D H : Submodule ℂ V}

def Inherited {κ : Type} (F : Square ℂ ι) (G : Square ℂ κ) :=
  ∃ j : κ ↪ ι, ∀ i, G.output i = F.output (j i)

theorem cancel {X : Type} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    {T : Submodule ℂ Mat4} (c : CorrectOn F T) (u : X →ₗ[ℂ] Mat4)
    (kill : ∀ a, ∀ B ∈ T, u a * B = 0)
    (sep : ∀ a, (∀ i, F.left i (u a) = 0) → a = 0) :
    ∃ (r : ℕ) (G : Square ℂ (Fin r)), r + finrank ℂ X = Fintype.card ι ∧
      CorrectOn G T ∧ Inherited F G := by
  classical
  obtain ⟨p,L,fix⟩ := ReadSubstitution.cancel_reads F.left (fun i => (F.left i).comp u) sep
  let s := (Finset.univ.map p)ᶜ
  let R := (LinearMap.id : Mat4 →ₗ[ℂ] Mat4) + u.comp L
  let G : Square ℂ ↥s := ⟨fun i => (F.left i).comp R, fun i => F.right i, fun i => F.output i⟩
  let e := (Fintype.equivFin ↥s).symm
  refine ⟨_,G.reindex e,?_,?_,?_⟩
  · have a := (Finset.univ.map p).card_compl_add_card
    rw [Fintype.card_coe]
    simpa only [s,Finset.card_map,Finset.card_univ,Fintype.card_fin] using a
  · intro B hb M
    rw [Formula.eval_reindex]
    let f := fun i => (F.left i (R M) * F.right i B) • F.output i
    have sub : ∀ i, f i ≠ 0 → i ∈ s := by
      intro i ne
      apply Finset.mem_compl.mpr
      intro h
      obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp h
      have z : F.left (p j) M + F.left (p j) (u (L M)) = 0 := fix M j
      exact ne (by change (F.left (p j) (M + u (L M)) * _) • _ = _; rw [map_add,z,zero_mul,zero_smul])
    have eq : G.eval M B = F.eval (R M) B :=
      (Finset.sum_subtype s (fun _ => Iff.rfl) f).symm.trans (Fintype.sum_subset sub)
    rw [eq,c B hb]
    change (M + u (L M)) * B = _
    rw [Matrix.add_mul,kill _ B hb,add_zero]
  · exact ⟨⟨fun i => (e i).val,fun _ _ h => e.injective (Subtype.ext h)⟩,fun _ => rfl⟩

variable [DecidableEq ι]
theorem crop (h : Correct F) (D : Submodule ℂ V) (s : Finset ι) :
    ∃ (r : ℕ) (G : Square ℂ (Fin r)), r + rk (visible F.transpose (ann D) sᶜ) = sᶜ.card ∧
      CorrectOn G (isolated F D s) ∧ Inherited F G := by
  let W := visible F.transpose (ann D) sᶜ
  obtain ⟨a,ha⟩ := W.rangeRestrict.exists_rightInverse_of_surjective W.range_rangeRestrict
  let u := trMat.comp ((columnsIn (ann D)).subtype.comp a)
  have kill (v) (B) (hb : B ∈ isolated F D s) : u v * B = 0 :=
    inner_zero (a v).property ((isolated_iff _ _ _ _).mp hb).1
  have sep (v) (z : ∀ i, (retain F sᶜ).left i (u v) = 0) : v = 0 := by
    have v' : W.rangeRestrict (a v) = v := LinearMap.congr_fun ha v
    rw [← v']
    exact Subtype.ext (funext z)
  have c : CorrectOn (retain F sᶜ) (isolated F D s) := by
    intro B b M
    exact retain_eval F h sᶜ _ _ fun i hi =>
      Or.inr (((isolated_iff _ _ _ _).mp b).2 i (Finset.notMem_compl.mp hi))
  obtain ⟨r,G,e,cor,j,hj⟩ := cancel c u kill sep
  rw [Fintype.card_coe] at e
  exact ⟨r,G,e,cor,⟨fun i => (j i).val,fun _ _ h => j.injective (Subtype.ext h)⟩,hj⟩

end Rank41.Restriction

#print axioms Rank41.Restriction.crop
#print axioms Rank41.Restriction.cancel
