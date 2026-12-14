import ExtraRowOpen

/-! # Two small row projections must have the same image -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter

open Poles
variable {r : Radial 40} {s : Split r} {b : V} {B : r.pairSpace} {J : Finset (Fin 40)}


theorem uniform_image {L M : T →ₗ[ℂ] V} (a : rk L ≤ 3) (_b : rk M ≤ 3)
    (d : rk (L+M) ≤ 3) (z : ∀ x, L x = 0 → M x = 0 → x = 0) :
    LinearMap.range L ≤ LinearMap.range M := by
  let U := LinearMap.ker L
  have t : U ⊓ LinearMap.ker M = ⊥ :=
    bot_unique (fun x h => (show x = 0 from z _ h.1 h.2))
  have f := Twv.balance U M
  rw [t,finrank_bot,add_zero] at f
  have r := L.finrank_range_add_finrank_ker
  rw [dimT] at r
  have h : 3 ≤ finrank ℂ (U.map M) := by rw [f]; unfold U; unfold rk at a; omega
  have k : U.map M ≤ LinearMap.range (L+M) := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨x,by rw [LinearMap.add_apply,show L x = 0 from hx,zero_add]⟩
  have p : LinearMap.range (L+M) ≤ LinearMap.range M :=
    (Submodule.eq_of_le_of_finrank_le k (d.trans h)).ge.trans (by rintro _ ⟨x,_,rfl⟩; exact ⟨x,rfl⟩)
  rintro _ ⟨x,rfl⟩
  have v := p (LinearMap.mem_range_self (L+M) x)
  rw [LinearMap.add_apply] at v
  exact (Submodule.add_mem_iff_left _ (LinearMap.mem_range_self M x)).mp v

theorem common_kill {U : Submodule ℂ V} (d : finrank ℂ U ≤ 3) :
    ∃ v : V, v ≠ 0 ∧ ∀ u ∈ U, u ⬝ᵥ v = 0 := by
  have n : ¬ (⊤ : Submodule ℂ V) ≤ U := by
    intro l
    rw [top_unique l,finrank_top,dimV] at d
    contradiction
  obtain ⟨x,h,nx⟩ := SetLike.not_le_iff_exists.mp n
  obtain ⟨v,g,e⟩ := separate_vec nx
  exact ⟨v,fun z => g (by rw [z,dotProduct_zero]),e⟩

end Rank41.Extra

#print axioms Rank41.Extra.uniform_image
