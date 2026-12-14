import QuintEight

/-! # Orthogonal complements among the active coordinates -/

noncomputable section
namespace Rank41.Radial.Quint
open Module Matrix Rank41.Incidence Restriction Pencil
open CoefficientRankSum RectangularCompletion

variable {r s : Radial 40}

open Twv


abbrev Code := Submodule ℂ (Words 40)

def maskDual (A : Code) : Words 40 →ₗ[ℂ] A →ₗ[ℂ] ℂ :=
  (A.subtype.lcomp ℂ ℂ).comp (dotProductBilin ℂ ℂ)

def orth (r : Radial 40) (A : Code) := supportedOff r.I ⊓ LinearMap.ker (maskDual A)

theorem orth_iff {A : Code} {w : Words 40} :
    w ∈ orth r A ↔ w ∈ supportedOff r.I ∧ ∀ x ∈ A, w ⬝ᵥ x = 0 :=
  ⟨fun h => ⟨h.1,fun _ m => LinearMap.congr_fun (LinearMap.mem_ker.mp h.2) ⟨_,m⟩⟩,
    fun h => ⟨h.1,LinearMap.mem_ker.mpr (LinearMap.ext fun y => h.2 _ y.property)⟩⟩

theorem orth_size {A : Code} (two : r.I.card = 2) (off : A ≤ supportedOff r.I) :
    finrank ℂ A + finrank ℂ (orth r A) = 38 := by
  let P := (maskDual (supportedOff r.I)).domRestrict A
  have i : Function.Injective P := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x h
    apply Subtype.ext
    funext j
    by_cases e : j ∈ r.I
    · exact (Rank41.off_iff _ _).mp (off x.property) _ e
    have u : Pi.single j 1 ∈ supportedOff r.I := (Rank41.off_iff _ _).mpr (r.off_single e)
    have g : x.val ⬝ᵥ (Pi.single j 1 : Words 40) = 0 :=
      LinearMap.congr_fun h ⟨_,u⟩
    simpa using g
  have e : P.flip = (maskDual A).domRestrict (supportedOff r.I) :=
    LinearMap.ext fun x => LinearMap.ext fun y => dotProduct_comm y.val x.val
  have y := Twv.balance (supportedOff r.I) (maskDual A)
  rw [← LinearMap.range_domRestrict,← e] at y
  have b := LinearMap.finrank_range_dualMap_eq_finrank_range P
  have v : LinearMap.range P.flip = LinearMap.range P.dualMap := by
    ext f
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨LinearMap.applyₗ x,rfl⟩
    rintro ⟨l,rfl⟩
    obtain ⟨x,h⟩ := (Module.evalEquiv ℂ (supportedOff r.I)).surjective l
    exact ⟨x,by rw [← h];rfl⟩
  rw [v,b,LinearMap.finrank_range_of_inj i] at y
  have t := dim_off r.I
  rw [two,Fintype.card_fin] at t
  exact y.trans (Nat.add_left_cancel (n := 2) t)

def Located (D : Code) (I : Finset (Fin 40)) := ∀ w ∈ D, ∀ i ∉ I, w i = 0

theorem Located.add {D E : Code} {I J : Finset (Fin 40)}
    (d : Located D I) (e : Located E J) :
    Located (D ⊔ E) (I ∪ J) := by
  intro x h i m
  obtain ⟨u,p,v,q,rfl⟩ := Submodule.mem_sup.mp h
  rw [Pi.add_apply,d _ p i (fun k => m (Finset.mem_union_left _ k)),
    e _ q i (fun k => m (Finset.mem_union_right _ k)),add_zero]

theorem Located.sum {D E : Code} {I J : Finset (Fin 40)}
    (d : Located D I) (e : Located E J) (u : Disjoint I J) :
    finrank ℂ (D ⊔ E : Code) = finrank ℂ D + finrank ℂ E := by
  have z : D ⊓ E = ⊥ := by
    apply bot_unique
    rintro w ⟨p,q⟩
    exact funext fun i => if h : i ∈ I then e w q i (Finset.disjoint_left.mp u h) else d w p i h
  have k := Submodule.finrank_sup_add_finrank_inf_eq D E
  rwa [z,finrank_bot,add_zero] at k

end Rank41.Radial.Quint

#print axioms Rank41.Radial.Quint.orth_size
#print axioms Rank41.Radial.Quint.Located.sum
