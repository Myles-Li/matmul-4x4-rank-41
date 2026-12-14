import ExtnFrequent

/-! # The visible diagonal parameter of a family of matches -/

noncomputable section
namespace Rank41.Extn
open Module Matrix Rank41.Incidence Radial Motion Pencil Filter
variable {n : ℕ} (r : Radial n)

structure Track (r : Radial n) (b : V) where
  good : Good r b
  flow : Flexible r b
  w : Witness r b
  v : Witness r b
  m : Match (reads r b) w.u v.u
  full : v.full
  slopes : ∃ᶠ h : ℂ in cofinite, ∃ z : Witness r b, z.full ∧ Witness.Slope m z h

variable {r} {b : V}

namespace Track

open scoped Classical

theorem choose (a : Good r b) (t : Flexible r b) (h : Many r b) : Nonempty (Track r b) := by
  obtain ⟨w,v,m,hv,d⟩ := Witness.choose_pair a t h
  exact ⟨⟨a,t,w,v,m,hv,Witness.slopes m a t hv d⟩⟩

variable (k : Track r b)

def J : Set (Fin n) :=
  {i | i ∈ visible (r.thin b) ∧ ∃ x, reads r b i (k.m.P x) ≠ 0}

def t : Words n := fun i => k.w.u i / k.v.u i

def S : Submodule ℂ T := LinearMap.range k.m.P ⊔ LinearMap.range k.m.L

def code : T →ₗ[ℂ] Words n := LinearMap.pi fun i =>
  if i ∈ k.J then reads r b i else 0

def scaled : Words n →ₗ[ℂ] Words n := LinearMap.pi fun i =>
  if i ∈ k.J then (k.w.u i)⁻¹ • LinearMap.proj i else 0

theorem code_in {i} (h : i ∈ k.J) (x) : k.code x i = reads r b i x := by simp [code,h]
theorem code_out {i} (h : i ∉ k.J) (x) : k.code x i = 0 := by simp [code,h]
theorem scaled_in {i} (h : i ∈ k.J) (x) : k.scaled x i = (k.w.u i)⁻¹ * x i := by simp [scaled,h]
theorem scaled_out {i} (h : i ∉ k.J) (x) : k.scaled x i = 0 := by simp [scaled,h]

theorem ratio {i} (hi : i ∈ visible (r.thin b)) (x) :
    reads r b i (k.m.L x) = k.t i * reads r b i (k.m.P x) := by
  have e : k.w.u i * reads r b i (k.m.P x) =
      k.v.u i * reads r b i (k.m.L x) := congrFun (k.m.eq x) i
  unfold t
  rw [div_mul_eq_mul_div,eq_div_iff (k.full i hi),e,mul_comm]

theorem no_read {i} (hi : i ∈ visible (r.thin b)) (hj : i ∉ k.J) {x} (m : x ∈ k.S) :
    reads r b i x = 0 := by
  have d (x) : reads r b i (k.m.P x) = 0 := not_ne_iff.mp (fun h => hj ⟨hi,x,h⟩)
  obtain ⟨_,⟨u,rfl⟩,_,⟨v,rfl⟩,rfl⟩ := Submodule.mem_sup.mp m
  rw [map_add,k.ratio hi,d,d,mul_zero,zero_add]

theorem ratio_at {h : ℂ} {z : Witness r b} {c : ℂ} (e : ∀ x, diagonal (reads r b) k.w.u (k.m.P x) =
    c • diagonal (reads r b) z.u (k.m.L x - h • k.m.P x)) {i} (hi : i ∈ k.J) :
    k.w.u i = c * z.u i * (k.t i - h) := by
  obtain ⟨ht,x,nx⟩ := hi
  apply mul_right_cancel₀ nx
  have t : k.w.u i * reads r b i (k.m.P x) =
      c * (z.u i * reads r b i (k.m.L x - h • k.m.P x)) := congrFun (e x) i
  rw [t,map_sub,map_smul,smul_eq_mul,k.ratio ht]
  ring

theorem nz {i} (hi : i ∈ k.J) : k.w.u i ≠ 0 := by
  obtain ⟨h,⟨z,nz,c,nc,e⟩,nh⟩ := (k.slopes.and_eventually (eventually_cofinite_ne (k.t i))).exists
  rw [k.ratio_at e hi]
  exact mul_ne_zero (mul_ne_zero nc (nz i hi.1)) (sub_ne_zero.mpr (Ne.symm nh))

theorem convert {h : ℂ} {z : Witness r b} {c : ℂ} (e : ∀ x, diagonal (reads r b) k.w.u (k.m.P x) =
    c • diagonal (reads r b) z.u (k.m.L x - h • k.m.P x)) (x : T) :
    k.code x = (LinearMap.mulLeft ℂ k.t - h • (LinearMap.id : Module.End ℂ (Words n)))
      (k.scaled (c • diagonal (reads r b) z.u x)) := by
  funext i
  rw [LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.id_apply,LinearMap.mulLeft_apply,
    Pi.sub_apply,Pi.mul_apply,Pi.smul_apply,smul_eq_mul,← sub_mul]
  by_cases hi : i ∈ k.J
  · rw [k.code_in hi,k.scaled_in hi,Pi.smul_apply,smul_eq_mul,diagonal_apply]
    calc
      _ = ((k.w.u i)⁻¹ * k.w.u i) * reads r b i x := by rw [inv_mul_cancel₀ (k.nz hi),one_mul]
      _ = _ := by rw [k.ratio_at e hi]; ring
  rw [k.code_out hi,k.scaled_out hi,mul_zero]

theorem code_L (x : Two) : k.code (k.m.L x) = k.t * k.code (k.m.P x) := by
  funext i
  rw [Pi.mul_apply]
  by_cases h : i ∈ k.J
  · rw [k.code_in h,k.code_in h,k.ratio h.1]
  rw [k.code_out h,k.code_out h,mul_zero]

end Track
end Rank41.Extn

#print axioms Rank41.Extn.Track.convert
