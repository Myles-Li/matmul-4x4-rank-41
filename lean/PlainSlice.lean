import PlainSystem

/-! # Cost of restricting an array to a hyperplane -/

noncomputable section
namespace Rank41.Twv
open Module Matrix Rank41.Incidence Rank41.Radial
open Pencil Restriction CoefficientRankSum RectangularCompletion

namespace Pencil2
variable {X E Z D : Type}
    [AddCommGroup X] [Module ℂ X]
    [AddCommGroup E] [Module ℂ E]
    [AddCommGroup Z] [Module ℂ Z]
    [AddCommGroup D] [Module ℂ D]

variable {b : D →ₗ[ℂ] ℂ}

def strip (b : D →ₗ[ℂ] ℂ) : Z →ₗ[ℂ] D →ₗ[ℂ] Z where
  toFun z := b.smulRight z
  map_add' x y := LinearMap.ext fun v => smul_add (b v) x y
  map_smul' c x := LinearMap.ext fun v => smul_comm (b v) c x

theorem strip_at (b : D →ₗ[ℂ] ℂ) (z : Z) (v : D) : strip b z v = b v • z := rfl

def slice (H : Submodule ℂ (D →ₗ[ℂ] Z)) (b : D →ₗ[ℂ] ℂ) := H.comap (strip b)

theorem unit_at (n : b ≠ 0) : ∃ u, b u = 1 := by
  obtain ⟨x,h⟩ : ∃ x, b x ≠ 0 := by
    by_contra! k
    exact n (LinearMap.ext k)
  exact ⟨(b x)⁻¹ • x,by rw [map_smul,smul_eq_mul,inv_mul_cancel₀ h]⟩

theorem hyperplane [FiniteDimensional ℂ D] (n : b ≠ 0) :
    finrank ℂ (LinearMap.ker b) + 1 = finrank ℂ D := by
  obtain ⟨x,h⟩ := unit_at n
  have s : Function.Surjective b := fun c => ⟨c • x,by rw [map_smul,h,smul_eq_mul,mul_one]⟩
  have d := b.finrank_range_add_finrank_ker
  rwa [LinearMap.range_eq_top.mpr s,finrank_top,finrank_self,add_comm] at d

theorem supported_strip {f : D →ₗ[ℂ] Z} {x : D} (v : b x = 1)
    (k : ∀ u, b u = 0 → f u = 0) : strip b (f x) = f := by
  ext y
  have h := k (y - b y • x) (by rw [map_sub,map_smul,v,smul_eq_mul,mul_one,sub_self])
  rw [map_sub,map_smul,sub_eq_zero] at h
  exact h.symm

theorem slice_size [FiniteDimensional ℂ D] [FiniteDimensional ℂ Z]
    (H : Submodule ℂ (D →ₗ[ℂ] Z)) (n : b ≠ 0) :
    finrank ℂ (H.map ((LinearMap.ker b).subtype.lcomp ℂ Z)) +
      finrank ℂ (slice H b) = finrank ℂ H := by
  obtain ⟨x,h⟩ := unit_at n
  let p := (LinearMap.ker b).subtype.lcomp ℂ Z
  have l : H ⊓ LinearMap.ker p = (slice H b).map (strip b) := by
    ext f
    constructor
    · rintro ⟨m,k⟩
      have e : strip b (f x) = f :=
        supported_strip h fun u v => LinearMap.congr_fun (LinearMap.mem_ker.mp k) ⟨u,v⟩
      exact ⟨_,show strip b (f x) ∈ H by rwa [e],e⟩
    rintro ⟨z,m,rfl⟩
    exact ⟨m,LinearMap.mem_ker.mpr (LinearMap.ext fun u => show b u.val • z = 0 by
      rw [LinearMap.mem_ker.mp u.property,zero_smul])⟩
  have i : Function.Injective ((strip b).domRestrict (slice H b)) := by
    intro u v k
    have e : b x • u.val = b x • v.val := LinearMap.congr_fun k x
    rw [h,one_smul,one_smul] at e
    exact Subtype.ext e
  have a := balance H p
  have j := LinearMap.finrank_range_of_inj i
  rw [LinearMap.range_domRestrict] at j
  rwa [l,j] at a

namespace System
variable (s : System X E Z D)

abbrev atRow (b : D →ₗ[ℂ] ℂ) := slice (LinearMap.range s.R) b
abbrev atScore (b : D →ₗ[ℂ] ℂ) := slice s.S b

theorem cut_rank [FiniteDimensional ℂ D] [FiniteDimensional ℂ E] (n : b ≠ 0) :
    (s.cut b).q + finrank ℂ (s.atRow b) = s.q := by
  have a := slice_size (LinearMap.range s.R) n
  rwa [← LinearMap.range_comp] at a

theorem cut_size [FiniteDimensional ℂ D] [FiniteDimensional ℂ Z] (n : b ≠ 0) :
    (s.cut b).size + finrank ℂ (s.atScore b) = s.size := slice_size s.S n

theorem present {x : X} {e : E} (p : s.R x = strip b e) : x ∈ (s.cut b).W :=
  LinearMap.mem_ker.mpr (LinearMap.ext fun u => show s.R x u.val = 0 by
    rw [p,strip_at,LinearMap.mem_ker.mp u.property,zero_smul])

end System

end Pencil2

end Rank41.Twv

#print axioms Rank41.Twv.Pencil2.System.cut_rank
#print axioms Rank41.Twv.Pencil2.System.cut_size
