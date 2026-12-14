import MinorClip
import TwvLayer

/-! # A fixed exceptional line for a compression space -/

noncomputable section
namespace Rank41.Minor
open Module Matrix Rank41.Incidence

open Radial Motion Filter

variable {X Y : Type} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    [AddCommGroup Y] [Module ℂ Y] [FiniteDimensional ℂ Y]
    {A : V →ₗ[ℂ] X →ₗ[ℂ] Y}


def Wide (A : V →ₗ[ℂ] X →ₗ[ℂ] Y) : Prop :=
  ∀ S : Submodule ℂ Y, (∀ a, LinearMap.range (A a) ≤ S) → 4 ≤ finrank ℂ S

theorem cost {C : Submodule ℂ Y} {v : X} (h : Compresses A C v) (a : Wide A) :
    3 ≤ rk (C.mkQ.comp (A.flip v)) := by
  let G := LinearMap.range (A.flip v)
  have high : 4 ≤ finrank ℂ (G ⊔ C : Submodule ℂ Y) := by
    apply a
    rintro b _ ⟨x,rfl⟩
    obtain ⟨d,k⟩ := h.2 b x
    exact Submodule.mem_sup.mpr ⟨_,G.smul_mem d (show A b v ∈ G from ⟨b,rfl⟩),
      _,k,add_sub_cancel _ _⟩
  have d := Submodule.finrank_sup_add_finrank_inf_eq G C
  have e := Twv.balance G C.mkQ
  rw [Submodule.ker_mkQ] at e
  rw [rk,LinearMap.range_comp]
  have m := h.1
  change 3 ≤ finrank ℂ (G.map C.mkQ)
  omega

theorem image_line {C : Submodule ℂ Y} {v : X} (h : Compresses A C v)
    {z : V} (d : rk (A z) = 2) :
    C ≤ LinearMap.range (A z) := by
  let U := LinearMap.range (A z)
  have a : U ≤ C ⊔ Submodule.span ℂ {A z v} := by
    rintro _ ⟨x,rfl⟩
    obtain ⟨t,k⟩ := h.2 z x
    exact Submodule.mem_sup.mpr ⟨_,k,_,Submodule.mem_span_singleton.mpr ⟨t,rfl⟩,
      sub_add_cancel _ _⟩
  have p : finrank ℂ (Submodule.span ℂ {A z v}) ≤ 1 := by
    by_cases e : A z v = 0
    · rw [e,Submodule.span_singleton_eq_bot.mpr rfl,finrank_bot]; decide
    exact (finrank_span_singleton e).le
  have e := (C.finrank_add_le_finrank_add_finrank (Submodule.span ℂ {A z v})).trans
    (Nat.add_le_add h.1.le p)
  exact le_sup_left.trans (Submodule.eq_of_le_of_finrank_le a (e.trans d.ge)).ge

open Pencil Restriction

theorem on_wall {C : Submodule ℂ Y} {v : X} (h : Compresses A C v) (a : Wide A)
    {z y : V} (d : rk (A z) = 2) {D : Submodule ℂ V}
    (dc : finrank ℂ D = 2) (sub : D ≤ perp y)
    (e : ∀ b ∈ D, LinearMap.range (A b) ≤ LinearMap.range (A z)) :
    y ∈ ann (LinearMap.ker (C.mkQ.comp (A.flip v))) ∧
      ann (LinearMap.ker (C.mkQ.comp (A.flip v))) ≠ ⊤ := by
  let L := C.mkQ.comp (A.flip v)
  let K := LinearMap.ker L
  let U := LinearMap.range (A z)
  have q := Twv.balance U C.mkQ
  rw [Submodule.ker_mkQ,inf_eq_right.mpr (image_line h d),h.1] at q
  have p : D.map L ≤ U.map C.mkQ := by
    rintro _ ⟨b,m,rfl⟩
    exact ⟨_,e _ m ⟨v,rfl⟩,rfl⟩
  have j := Submodule.finrank_mono p
  have x := Twv.balance D L
  have t : 3 ≤ finrank ℂ (LinearMap.range L) := cost h a
  have r : finrank ℂ (LinearMap.range L) + finrank ℂ K = 4 :=
    L.finrank_range_add_finrank_ker.trans dimV
  change finrank ℂ U = 2 at d
  change _ + finrank ℂ (D ⊓ K : Submodule ℂ V) = _ at x
  have z' : K ≤ D := (Submodule.eq_of_le_of_finrank_le (inf_le_right : D ⊓ K ≤ K)
    (by omega)).ge.trans inf_le_left
  refine ⟨ann_iff.mpr (fun _ w => sub (z' w)),?_⟩
  intro eq
  have m := ann_dim K
  change ann K = ⊤ at eq
  rw [eq,finrank_top,dimV] at m
  have l := Submodule.finrank_mono (inf_le_right : D ⊓ K ≤ K)
  omega

end Rank41.Minor

#print axioms Rank41.Minor.on_wall
