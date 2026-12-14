import MinorRank

/-! # Splitting the projected family of rank one -/

noncomputable section
namespace Rank41.Minor
open Module Matrix Rank41.Incidence

open Radial Motion Filter

variable {X Y : Type} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    [AddCommGroup Y] [Module ℂ Y] [FiniteDimensional ℂ Y]
    {A : V →ₗ[ℂ] X →ₗ[ℂ] Y}


def clipped (A : V →ₗ[ℂ] X →ₗ[ℂ] Y) (H : Submodule ℂ X) :=
  (LinearMap.lcomp ℂ Y H.subtype).comp A

theorem clipped_small (p : ∀ b, rk (A b) ≤ 2)
    {U : Submodule ℂ Y} {w : V} {v : X} (q : modSpace A U w v ≠ 0)
    {H : Submodule ℂ X} (into : ∀ b, H ≤ LinearMap.ker (modSpace A U b)) :
    ∀ b, rk (clipped A H b) ≤ 1 := by
  let B := clipped A H
  intro b
  by_contra! m
  have h (a) (g : rk (B b) ≤ rk (B a)) : modSpace A U a v = 0 := by
    have sub : LinearMap.range (B a) ≤ LinearMap.range (A a) :=
      LinearMap.range_comp_le_range H.subtype (A a)
    have eq := Submodule.eq_of_le_of_finrank_le sub
      ((p _).trans ((show 2 ≤ rk (B b) from m).trans g))
    obtain ⟨x,hx⟩ := eq.ge (show A a v ∈ LinearMap.range (A a) from ⟨v,rfl⟩)
    apply mod_iff.mpr
    rw [← hx]
    exact mod_iff.mp (into a x.property)
  obtain ⟨t,e⟩ := (keep_rank (B b) (B w)).exists
  rw [← map_smul,← map_sub] at e
  have a := h _ e
  rw [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,h b le_rfl,smul_zero,sub_zero] at a
  exact q a

def Compresses (A : V →ₗ[ℂ] X →ₗ[ℂ] Y) (C : Submodule ℂ Y) (v : X) :=
  finrank ℂ C = 1 ∧ ∀ a x, ∃ t : ℂ, A a x - t • A a v ∈ C

theorem compressed {z : V} (p : ∀ b, rk (A b) ≤ rk (A z))
    (two : rk (A z) = 2) {U : Submodule ℂ Y} (hu : U = LinearMap.range (A z))
    (q : ∀ b, rk (modSpace A U b) ≤ 1)
    {w : V} {v : X} (nw : modSpace A U w v ≠ 0)
    (keep : ∀ a, LinearMap.ker (modSpace A U w) ≤ LinearMap.ker (modSpace A U a)) :
    (∀ a, LinearMap.ker (A z) ≤ LinearMap.ker (A a)) ∨ ∃ C, Compresses A C v := by
  let L := modSpace A U w
  let H := LinearMap.ker L
  let B := clipped A H
  have ker : LinearMap.ker (A z) ≤ H := by
    intro x hx
    apply mod_iff.mpr
    rw [hu]
    apply vary_kernel (A z) (A w) _ (LinearMap.mem_ker.mp hx)
    exact Eventually.of_forall (fun t => by rw [← map_smul,← map_sub]; exact p _)
  have small := clipped_small (fun b => (p b).trans two.le) nw keep
  have hit : ∃ x, B z x ≠ 0 := by
    by_contra! h
    have low : rk (A z) ≤ rk L :=
      rk_mono (fun x hx => h ⟨x,hx⟩)
    exact (show ¬ 2 ≤ 1 by decide) (two.ge.trans (low.trans (q w)))
  obtain ⟨x,nx⟩ := hit
  rcases one_way (A := B) small nx with a|a
  · left
    intro b t ht
    exact a b (show (⟨t,ker ht⟩ : H) ∈ LinearMap.ker (B z) from ht)
  right
  refine ⟨LinearMap.range (B z),?_,?_⟩
  · rw [Extn.same_line _ (small z) nx]
    exact finrank_span_singleton nx
  intro b t
  have u : L t ∈ LinearMap.range L := ⟨_,rfl⟩
  rw [Extn.same_line L (q w) nw] at u
  obtain ⟨d,hd⟩ := Submodule.mem_span_singleton.mp u
  have k : t - d • v ∈ H := LinearMap.mem_ker.mpr (by rw [map_sub,map_smul,hd,sub_self])
  refine ⟨d,a b ⟨⟨_,k⟩,?_⟩⟩
  exact (map_sub (A b) _ _).trans (by rw [map_smul])

end Rank41.Minor

#print axioms Rank41.Minor.compressed
