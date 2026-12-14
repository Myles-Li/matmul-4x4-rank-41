import ExtnChannels

/-! # The pencil of radial leakage spaces -/

noncomputable section
namespace Rank41.Extn
open Module Matrix Rank41.Incidence Radial Motion Pencil Filter
variable {n : ℕ} (r : Radial n)

def pulseMap (b : V) : Words n →ₗ[ℂ] Sheet where
  toFun := pulse r b
  map_add' u v := by
    apply LinearMap.ext
    intro x
    change energy r b _ = energy r b _ + energy r b _
    rw [← map_add]
    apply congrArg
    funext i
    rw [diagonal_apply,Pi.add_apply,Pi.add_apply,diagonal_apply,diagonal_apply,add_mul]
  map_smul' c u := by
    apply LinearMap.ext
    intro x
    change energy r b _ = c • energy r b _
    rw [← map_smul]
    apply congrArg
    funext i
    rw [diagonal_apply,Pi.smul_apply,Pi.smul_apply,diagonal_apply,smul_eq_mul,smul_eq_mul,mul_assoc]

theorem pulse_swap (b : V) (u : Words n) (x y : T) : pulse r b u x y = pulse r b u y x := by
  apply congrArg (out r.F)
  funext i
  change r.scale (r.panel b y) (diagonal (reads r b) u x) i =
    r.scale (r.panel b x) (diagonal (reads r b) u y) i
  rw [scale_apply,scale_apply,diagonal_apply,diagonal_apply,reads_apply,reads_apply]
  ring

def moving (b : V) (t : ℂ) : Submodule ℂ (Words n) where
  carrier := {u | u ∈ active r ∧ ∀ x, tilt r b t x = 0 → pulse r b u x = 0}
  zero_mem' := ⟨Submodule.zero_mem _,fun x _ => by
    change pulseMap r b 0 x = 0; rw [map_zero]; rfl⟩
  add_mem' {u v} h k := ⟨Submodule.add_mem _ h.1 k.1,fun x hx => by
    change pulseMap r b (u+v) x = 0
    rw [map_add,LinearMap.add_apply,show pulseMap r b u x = 0 from h.2 x hx,
      show pulseMap r b v x = 0 from k.2 x hx,add_zero]⟩
  smul_mem' c u h := ⟨Submodule.smul_mem _ c h.1,fun x hx => by
    change pulseMap r b (c • u) x = 0
    rw [map_smul,LinearMap.smul_apply,show pulseMap r b u x = 0 from h.2 x hx,smul_zero]⟩

variable {r} {b : V} {t : ℂ}

theorem tilted_column (a : Good r b) (t : ℂ) :
    ∃ x, r.y ⬝ᵥ x = -t ∧ b ⬝ᵥ x = 1 := by
  obtain ⟨z,yz,bz⟩ := a.normal.1
  let w := (b ⬝ᵥ z)⁻¹ • z
  have yw : r.y ⬝ᵥ w = 0 := by unfold w; rw [dotProduct_smul,yz,smul_zero]
  have bw : b ⬝ᵥ w = 1 := by unfold w; rw [dotProduct_smul,smul_eq_mul,inv_mul_cancel₀ bz]
  refine ⟨w-t • (r.v - (b ⬝ᵥ r.v) • w),?_,?_⟩
  · rw [dotProduct_sub,yw,dotProduct_smul,dotProduct_sub,r.yv,dotProduct_smul,yw,smul_zero,
      sub_zero,smul_eq_mul,mul_one,zero_sub]
  rw [dotProduct_sub,bw,dotProduct_smul,dotProduct_sub,dotProduct_smul,bw,smul_eq_mul,smul_eq_mul,mul_one,
    sub_self,mul_zero,sub_zero]

theorem room_for (a : Good r b) (su : Function.Surjective (tilt r b t))
    (dim : finrank ℂ (channelSpace r b (tilt r b t)) ≤ 6) :
    ∃ R : Room, ∀ u ∈ moving r b t, Plays R (pulse r b u) := by
  have ph : LinearMap.range (rowsAt (tilt r b t)) ≤ channelSpace r b (tilt r b t) := by
    rintro _ ⟨v,rfl⟩
    obtain ⟨x,yx,bx⟩ := tilted_column a t
    refine ⟨colOuter v,channel_mem.mpr ?_,rfl⟩
    let M := vecMulVec x v
    refine ⟨send r.F r.X M,?_,?_⟩
    · intro i hi; rw [send_apply,r.silent _ hi,zero_mul]
    apply LinearMap.ext
    intro y
    rw [energy_apply,r.decode_x _ (r.panel_off a.cov _ _),panel_split,Matrix.add_mul]
    unfold M
    rw [vecMulVec_mul,vecMulVec_mul,vecMul_vecMulVec,vecMul_vecMulVec,yx,bx,one_smul,
      neg_smul,vecMulVec_neg,vecMulVec_smul]
    change _ = vecMulVec (y.1 - t • rho r b y) v
    rw [sub_vecMulVec,smul_vecMulVec,sub_eq_add_neg]
  refine ⟨⟨_,su,_,dim,ph⟩,fun u m => ⟨?_,pulse_swap _ _ _⟩⟩
  rintro _ ⟨x,rfl⟩
  obtain ⟨L,e⟩ := pre_at _ su (pulse r b u x) (by
    intro y hy
    rw [LinearMap.mem_ker,pulse_swap,m.2 y hy]; rfl)
  exact ⟨L,channel_mem.mpr ⟨_,diag_active a.cov _ _ _,e.symm⟩,e⟩

end Rank41.Extn

#print axioms Rank41.Extn.room_for
