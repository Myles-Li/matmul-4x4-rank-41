import ExtraLoss

/-! # Generic visibility dominates visibility at all finite parameters -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter

open Poles
variable {r : Radial 40} {s : Split r} {b : V} {B : r.pairSpace} {J : Finset (Fin 40)}


theorem all_general {ι : Type} [Finite ι] {P : ι → V → Prop} (h : ∀ i, General (P i)) :
    General (fun b => ∀ i, P i b) := by
  classical
  let _ := Fintype.ofFinite ι
  have a (s : Finset ι) : General (fun b => ∀ i ∈ s, P i b) := by
    induction s using Finset.induction_on with
    | empty => simp [General]
    | @insert i s _ ih =>
      simpa only [Finset.forall_mem_insert] using joint_general (h i) ih
  simpa using a Finset.univ

def blindAt (r : Radial 40) (i : Fin 40) :=
  LinearMap.ker ((LinearMap.proj i).comp (word r))

def rankAt (r : Radial 40) (i : Fin 40) (b : V) :=
  finrank ℂ (LinearMap.range ((Extn.rows r b).domRestrict (blindAt r i)))

def Peak (r : Radial 40) (b : V) := ∀ i c, rankAt r i c ≤ rankAt r i b

theorem peak_open (r : Radial 40) : General (Peak r) := by
  apply all_general (P := fun i b => ∀ c, rankAt r i c ≤ rankAt r i b)
  intro i
  let K := blindAt r i
  let _ := Module.addCommMonoidToAddCommGroup ℂ (M := K)
  let _ := Module.addCommMonoidToAddCommGroup ℂ (M := r.E)
  let L : V →ₗ[ℂ] K →ₗ[ℂ] r.E :=
    { toFun := fun b => (Extn.rows r b).domRestrict K
      map_add' := fun a b => by rw [map_add]; rfl
      map_smul' := fun t b => by rw [map_smul]; rfl }
  have h := rank_general (fun _ : Unit => L)
  obtain ⟨⟨x,hx⟩,e⟩ := h
  refine ⟨⟨x,hx ()⟩,?_⟩
  intro a ha b
  exact (e a (fun _ => ha) b).mono fun _ v => v ()

namespace Arc
variable (f : Arc s)

theorem smaller (peak : Peak r f.b) (t : ℂ) : hidden r f.v ⊆ hidden r (f.u t) := by
  intro i hi
  have m : f.v ∈ blindAt r i := hidden_iff.mp hi
  let K := blindAt r i
  let _ := Module.addCommMonoidToAddCommGroup ℂ (M := K)
  let _ := Module.addCommMonoidToAddCommGroup ℂ (M := r.E)
  let A (z) := (Extn.rows r z).domRestrict K
  have e : A f.b ⟨_,m⟩ = 0 := f.base
  have k : LinearMap.ker (A f.b) ≠ ⊥ := fun h => f.nv (congrArg Subtype.val
    (show (⟨_,m⟩ : K) = 0 from (LinearMap.ker_eq_bot.mp h) (e.trans (map_zero _).symm)))
  let c := f.a+t • f.b
  have low : finrank ℂ (LinearMap.range (A c)) < finrank ℂ K := by
    apply (peak i c).trans_lt
    have d := (A f.b).finrank_range_add_finrank_ker
    have n : 0 < finrank ℂ (LinearMap.ker (A f.b)) :=
      finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr k)
    exact (show ∀ a b d : ℕ, a+b=d → 0<b → a<d by intros; omega) _ _ _ d n
  obtain ⟨x,hx,nx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show LinearMap.ker (A c) ≠ ⊥ from fun q => low.ne
      (LinearMap.finrank_range_of_inj (LinearMap.ker_eq_bot.mp q)))
  have u : r.onPlane c = Extn.line x.val := by
    symm
    exact Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr
      (show x.val ∈ r.onPlane c from hx)) ((f.unique t).le.trans
        (finrank_span_singleton (fun h => nx (Subtype.ext h))).ge)
  exact hidden_iff.mpr (show f.u t ∈ K from
    ((Submodule.span_singleton_le_iff_mem _ K).mpr x.property) (u.le (f.finite t)))

end Arc

end Rank41.Extra

#print axioms Rank41.Extra.peak_open
#print axioms Rank41.Extra.Arc.smaller
