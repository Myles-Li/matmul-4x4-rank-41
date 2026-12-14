import DoubleRow

/-! # A proportional pair and the quotient by its coefficient line -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r}


variable {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]

def along (W : Type) [AddCommGroup W] [Module ℂ W] (s : Two) : W →ₗ[ℂ] W × W :=
  (s.1 • LinearMap.id).prod (s.2 • LinearMap.id)

def away (W : Type) [AddCommGroup W] [Module ℂ W] (s : Two) : W × W →ₗ[ℂ] W :=
  (s.2 • LinearMap.fst ℂ W W) - (s.1 • LinearMap.snd ℂ W W)

omit [FiniteDimensional ℂ W] in
theorem along_inj {s : Two} (n : s ≠ 0) : Function.Injective (along W s) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x h
  by_contra k
  exact n (Prod.ext
    ((smul_eq_zero.mp (show s.1 • x = 0 from congrArg Prod.fst h)).resolve_right k)
    ((smul_eq_zero.mp (show s.2 • x = 0 from congrArg Prod.snd h)).resolve_right k))

omit [FiniteDimensional ℂ W] in
theorem away_ker {s : Two} (n : s ≠ 0) :
    LinearMap.ker (away W s) = LinearMap.range (along W s) := by
  apply le_antisymm
  · rintro ⟨x,y⟩ h
    have k : s.2 • x = s.1 • y := sub_eq_zero.mp h
    by_cases a : s.1 = 0
    · have b : s.2 ≠ 0 := fun z => n (Prod.ext a z)
      rw [a,zero_smul] at k
      refine ⟨s.2⁻¹ • y,Prod.ext ?_ (smul_inv_smul₀ b y)⟩
      change s.1 • s.2⁻¹ • y = x
      rw [a,zero_smul,(smul_eq_zero.mp k).resolve_left b]
    exact ⟨s.1⁻¹ • x,Prod.ext (smul_inv_smul₀ a x)
      ((smul_comm _ _ _).trans (by rw [k,inv_smul_smul₀ a]))⟩
  rintro _ ⟨x,rfl⟩
  exact sub_eq_zero.mpr (smul_comm s.2 s.1 x)

theorem proportional {U : Submodule ℂ (W × W)} {L : Submodule ℂ W}
    (h : U ≤ L.prod L) (p : 0 < finrank ℂ U) (k : finrank ℂ L ≤ finrank ℂ U) :
    ∃ s : Two, s ≠ 0 ∧ ∃ x : W, x ≠ 0 ∧ along W s x ∈ U := by
  let f : U →ₗ[ℂ] L := ((LinearMap.fst ℂ W W).domRestrict U).codRestrict _
    fun x => (h x.property).1
  let g : U →ₗ[ℂ] L := ((LinearMap.snd ℂ W W).domRestrict U).codRestrict _
    fun x => (h x.property).2
  rcases singular_member f g p k with ⟨x,n,z⟩|⟨c,x,n,z⟩
  · have a : x.val.1 = 0 := congrArg Subtype.val z
    have b : x.val.2 ≠ 0 := fun v => n (Subtype.ext (Prod.ext a v))
    refine ⟨(0,1),by simp,_,b,?_⟩
    change ((0:ℂ) • x.val.2,(1:ℂ) • x.val.2) ∈ U
    rw [zero_smul,one_smul,← a]
    exact x.property
  have a : x.val.2 = c • x.val.1 := congrArg Subtype.val z
  have b : x.val.1 ≠ 0 := fun v => n (Subtype.ext (Prod.ext v (by rw [a,v,smul_zero];rfl)))
  refine ⟨(1,c),by simp,_,b,?_⟩
  change ((1:ℂ) • x.val.1,c • x.val.1) ∈ U
  rw [one_smul,← a]
  exact x.property

end Rank41.Ten

#print axioms Rank41.Ten.away_ker
#print axioms Rank41.Ten.proportional
