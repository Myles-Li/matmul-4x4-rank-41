import ExtraAugParity

/-! # Projection of the constrained four-space -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter

open Poles
variable {r : Radial 40} {s : Split r} {b : V} {B : r.pairSpace} {J : Finset (Fin 40)}


namespace Face
variable (p : Face s)

def core (b : V) : Submodule ℂ T := Submodule.span ℂ (Set.range (p.base b))

theorem core_four : finrank ℂ (p.core b) = 4 := by
  rw [core,finrank_span_eq_card (p.base_independent b),Fintype.card_fin]

def projectCore (b : V) (B : r.pairSpace) : V →ₗ[ℂ] p.core b →ₗ[ℂ] V where
  toFun u := (projectRow (s.H b B) u).domRestrict (p.core b)
  map_add' x y := by rw [map_add]; rfl
  map_smul' t x := by rw [map_smul]; rfl

theorem core_range (u : V) : LinearMap.range (p.projectCore b B u) =
    Submodule.span ℂ (Set.range (fun i => vecMul u (p.inner b B i))) := by
  change LinearMap.range ((projectRow (s.H b B) u).domRestrict _) = _
  rw [LinearMap.range_domRestrict,core,Submodule.map_span,← Set.range_comp]
  rfl

theorem same_core {L M : p.core b →ₗ[ℂ] V} (a : rk L ≤ 2) 
    (d : rk (L+M) ≤ 2) (z : ∀ x, L x = 0 → M x = 0 → x = 0) :
    LinearMap.range L ≤ LinearMap.range M := by
  let U := LinearMap.ker L
  have t : U ⊓ LinearMap.ker M = ⊥ :=
    bot_unique (fun x h => (show x = 0 from z _ h.1 h.2))
  have f := Twv.balance U M
  rw [t,finrank_bot,add_zero] at f
  have r := L.finrank_range_add_finrank_ker
  rw [p.core_four] at r
  have h : 2 ≤ finrank ℂ (U.map M) := by rw [f]; unfold U; unfold rk at a; omega
  have k : U.map M ≤ LinearMap.range (L+M) := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨x,by rw [LinearMap.add_apply,show L x = 0 from hx,zero_add]⟩
  have p : LinearMap.range (L+M) ≤ LinearMap.range M :=
    (Submodule.eq_of_le_of_finrank_le k (d.trans h)).ge.trans (by rintro _ ⟨x,_,rfl⟩; exact ⟨x,rfl⟩)
  rintro _ ⟨x,rfl⟩
  have v := p (LinearMap.mem_range_self (L+M) x)
  rw [LinearMap.add_apply] at v
  exact (Submodule.add_mem_iff_left _ (LinearMap.mem_range_self M x)).mp v

end Face

end Rank41.Extra

#print axioms Rank41.Extra.Face.same_core
#print axioms Rank41.Extra.Face.core_range
