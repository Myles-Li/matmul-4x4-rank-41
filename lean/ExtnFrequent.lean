import ExtnSlope

/-! # Infinitely many slopes and affine rank tests -/

noncomputable section
namespace Rank41.Extn
open Module Matrix Rank41.Incidence Radial Motion Pencil Filter
variable {n : ℕ} (r : Radial n)

namespace Witness
variable {r} {b : V} {w v : Witness r b} (m : Match (reads r b) w.u v.u)

theorem slopes (a : Good r b) (t : Flexible r b) (hv : v.full)
    (d : Rich rayOf (WithPair w m.P)) :
    ∃ᶠ h : ℂ in cofinite, ∃ z : Witness r b, z.full ∧ Slope m z h := by
  intro bad
  let S : Set ℂ := {h | ∃ z : Witness r b, z.full ∧ Slope m z h}
  have fs : S.Finite := by simpa only [not_not] using eventually_cofinite.mp bad
  let _ := fs.fintype
  choose z _ hz using fun x : S => x.property
  obtain ⟨u,h,k⟩ := d _ (Set.finite_range (fun x : S => (z x).rayOf))
  obtain ⟨c,hc⟩ := slope m a t hv h
  let x : S := ⟨c,u,h.1,hc⟩
  exact k ⟨x,slope_unique m a (hz x) hc⟩

end Witness

variable {X Y : Type} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    [AddCommGroup Y] [Module ℂ Y]

theorem affine_test (A B : X →ₗ[ℂ] Y) (s : ℂ) :
    ∀ᶠ t : ℂ in cofinite, rk (A-s • B) ≤ rk (A-t • B) := by
  have j : Function.Injective (fun t : ℂ => (t-s)⁻¹) := fun x y h =>
    sub_left_inj.mp (inv_injective h)
  filter_upwards [j.tendsto_cofinite.eventually (keep_rank (A-s • B) B),
    eventually_cofinite_ne s] with t h nt
  apply h.trans
  apply Submodule.finrank_mono
  rintro _ ⟨x,rfl⟩
  refine ⟨-((t-s)⁻¹) • x,?_⟩
  have z : B - (t-s)⁻¹ • (A-s • B) = -((t-s)⁻¹) • (A-t • B) := by
    rw [smul_sub,smul_sub,smul_smul,smul_smul]
    have e : -((t-s)⁻¹) * t = - (1 + (t-s)⁻¹ * s) := by field_simp [sub_ne_zero.mpr nt]; ring
    rw [e,neg_smul,neg_smul,add_smul,one_smul]
    abel
  rw [z,map_smul,LinearMap.smul_apply]

theorem shift_rank (D : X →ₗ[ℂ] X) (U V : Submodule ℂ X)
    (h : ∃ᶠ t : ℂ in cofinite, finrank ℂ ↥(U ⊔ V.map (D - t • LinearMap.id)) ≤
      finrank ℂ V + 1) :
    ∀ᶠ t : ℂ in cofinite, finrank ℂ ↥(U ⊔ V.map (D - t • LinearMap.id)) ≤
      finrank ℂ V + 1 := by
  let A := U.subtype.coprod (D.domRestrict V)
  let B := (0 : U →ₗ[ℂ] X).coprod V.subtype
  have e (t : ℂ) : LinearMap.range (A-t • B) = U ⊔ V.map (D-t • LinearMap.id) := by
    ext x
    constructor
    · rintro ⟨⟨u,v⟩,rfl⟩
      change u.val + D v.val - t • ((0:X) + v.val) ∈ _
      rw [zero_add,add_sub_assoc]
      exact Submodule.add_mem_sup u.property ⟨_,v.property,rfl⟩
    intro m
    obtain ⟨u,hu,_,⟨v,hv,rfl⟩,rfl⟩ := Submodule.mem_sup.mp m
    refine ⟨(⟨u,hu⟩,⟨v,hv⟩),?_⟩
    change u + D v - t • ((0:X) + v) = u + (D v - t • v)
    rw [zero_add,add_sub_assoc]
  apply Eventually.of_forall
  intro s
  obtain ⟨t,ht,k⟩ := (h.and_eventually (affine_test A B s)).exists
  rw [rk,rk,e,e] at k
  exact k.trans ht

end Rank41.Extn

#print axioms Rank41.Extn.Witness.slopes
#print axioms Rank41.Extn.shift_rank
