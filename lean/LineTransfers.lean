import SurfaceScalar

/-! # Physical transfers on a plane and its line sections -/

noncomputable section
namespace Rank41.Radial
open Module Matrix Rank41.Incidence
variable {n : ℕ} (r : Radial n)

open Motion


variable {b c : V} {B : r.pairSpace}

def normalPair (y b c : V) := ∃ z, y ⬝ᵥ z = 0 ∧ b ⬝ᵥ z = 0 ∧ c ⬝ᵥ z ≠ 0
abbrev FreeRow (y b : V) := ∃ z, y ⬝ᵥ z = 0 ∧ b ⬝ᵥ z ≠ 0

abbrev lineWords (b c : V) := r.thin b ⊓ LinearMap.ker (r.lateral c)

theorem dim_lineWords (nb : FreeRow r.y b) (nc : normalPair r.y b c) :
    finrank ℂ (r.lineWords b c) = 4 := by
  let L := (r.lateral c).domRestrict (r.thin b)
  obtain ⟨z,hy,hb,hc⟩ := nc
  have su : Function.Surjective L := by
    intro u
    let B := vecMulVec z ((c ⬝ᵥ z)⁻¹ • u)
    have h : vecMul r.y B = 0 := by rw [show B = _ from rfl,vecMul_vecMulVec,hy,zero_smul]
    have t : r.lateral b (send r.F r.X B) = 0 := by
      change vecMul b (r.splitWord (send r.F r.X B)) = 0
      rw [splitWord_eq,show B = _ from rfl,vecMul_vecMulVec,hb,zero_smul]
    refine ⟨⟨send r.F r.X B,⟨_,h,rfl⟩,t⟩,?_⟩
    change vecMul c (r.splitWord (send r.F r.X B)) = u
    rw [splitWord_eq,show B = _ from rfl,vecMul_vecMulVec,smul_inv_smul₀ hc]
  have eq : (LinearMap.ker L).map (r.thin b).subtype = r.lineWords b c := by
    ext w
    constructor
    · rintro ⟨u,e,rfl⟩; exact ⟨u.property,e⟩
    · rintro ⟨m,h⟩; exact ⟨⟨_,m⟩,h,rfl⟩
  have q := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr su,finrank_top,dimV,dim_thin _ nb] at q
  rw [← eq,Submodule.finrank_map_subtype_eq]
  omega

theorem physical_thin (g : r.Covered) (h : r.family b B = 0) :
    LinearMap.range (r.shot b B) ≤ r.thin b := by
  have e (x y : T) :
      r.decode (r.panel b y) (r.shot b B x) =
      vecMulVec y.1 (vecMul b (r.physical b B x)) := by
    rw [← (physical_at h x).2,decode_x _ _ (r.panel_off g _ _),
      panel_mul _ _ _ _ (physical_at h x).1]
  rintro _ ⟨t,rfl⟩
  refine ⟨⟨_,(physical_at h t).1,(physical_at h t).2⟩,?_⟩
  apply swap_rows (fun u => vecMul b (r.physical b B u)) _ t
  intro x y
  rw [← e,← e,shot_apply,shot_apply,decode_exchange]

def transRow (b c : V) (B : r.pairSpace) := (r.lateral c).comp (r.shot b B)

theorem transRow_rank (g : r.Covered) (nb : FreeRow r.y b) (nc : normalPair r.y b c)
    (h : r.family b B = 0) (inj : Function.Injective (r.shot b B)) :
    2 ≤ rk (r.transRow b c B) := by
  let L := r.transRow b c B
  have sub : LinearMap.range ((r.shot b B).domRestrict (LinearMap.ker L)) ≤ r.lineWords b c := by
    rintro _ ⟨⟨u,m⟩,rfl⟩
    exact ⟨r.physical_thin g h ⟨_,rfl⟩,m⟩
  have t := (Submodule.finrank_mono sub).trans (r.dim_lineWords nb nc).le
  have e : Function.Injective ((r.shot b B).domRestrict (LinearMap.ker L)) :=
    fun _ _ h => Subtype.ext (inj h)
  change finrank ℂ (LinearMap.range ((r.shot b B).domRestrict (LinearMap.ker L))) ≤ 4 at t
  rw [LinearMap.finrank_range_of_inj e] at t
  have f := L.finrank_range_add_finrank_ker
  rw [dimT] at f
  change 2 ≤ finrank ℂ (LinearMap.range L)
  omega

end Rank41.Radial

#print axioms Rank41.Radial.physical_thin
#print axioms Rank41.Radial.transRow_rank
