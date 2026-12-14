import ExtnThree

/-! # Stability of the number of response channels on the rotating radial plane -/

noncomputable section
namespace Rank41.Extn
open Module Matrix Rank41.Incidence Radial Motion Pencil Filter
variable {n : ℕ} (r : Radial n)

def pre (τ : T →ₗ[ℂ] V) : Operator →ₗ[ℂ] Channel where
  toFun L := L.comp τ
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def channelsOf (r : Radial n) (b : V) := (active r).map (energy r b)

def channelTest (r : Radial n) (b : V) (τ : T →ₗ[ℂ] V) :=
  (channelsOf r b).mkQ.comp (pre τ)

def channelSpace (r : Radial n) (b : V) (τ : T →ₗ[ℂ] V) :=
  (LinearMap.ker (channelTest r b τ)).map (pre τ)

theorem channel_mem {r : Radial n} {b : V} {τ : T →ₗ[ℂ] V} {L : Operator} :
    L ∈ LinearMap.ker (channelTest r b τ) ↔ L.comp τ ∈ channelsOf r b :=
  Submodule.Quotient.mk_eq_zero _

theorem pre_at (τ : T →ₗ[ℂ] V) (su : Function.Surjective τ)
    (M : Channel) (h : LinearMap.ker τ ≤ LinearMap.ker M) :
    ∃ L : Operator, L.comp τ = M := by
  obtain ⟨j,hj⟩ := Plays.right_split τ su
  refine ⟨M.comp j,LinearMap.ext fun x => ?_⟩
  have e : τ (j (τ x)) = τ x := LinearMap.congr_fun hj _
  have z : M (j (τ x)-x) = 0 := h (show _ ∈ LinearMap.ker τ by
    rw [LinearMap.mem_ker,map_sub,e,sub_self])
  exact sub_eq_zero.mp ((map_sub _ _ _).symm.trans z)

variable {r} {b : V}

theorem active_simult {w : Words n} (m : w ∈ active r)
    (h : ∀ x, x.1 = (0:V) → energy r b w x = 0) : w ∈ r.simult := by
  have x := h (radial 1 0) rfl
  rw [energy_apply,panel_unit] at x
  have y := h (radial 0 1) rfl
  have e : r.panel b (radial 0 1) = r.P := by
    rw [panel_apply]
    change r.surface b 0 + ((0:ℂ) • r.X + (1:ℂ) • r.P) = r.P
    rw [map_zero,one_smul,zero_smul,zero_add,zero_add]
  rw [energy_apply,e] at y
  have eq : r.scale r.X w = w := by
    funext i
    rw [r.scale_apply]
    by_cases h : r.F.left i r.X = 0
    · rw [m i ((mem_zeros _ _).mpr h),mul_zero]
    rw [div_self h,one_mul]
  exact ⟨(r.memS _).mpr ⟨(congrArg (out r.F) eq.symm).trans x,m⟩,y⟩

theorem ker_shrink {X Y : Type} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    [AddCommGroup Y] [Module ℂ Y] (F G : X →ₗ[ℂ] Y) :
    ∀ᶠ t : ℂ in cofinite, finrank ℂ (LinearMap.ker (F-t • G)) ≤ finrank ℂ (LinearMap.ker F) := by
  filter_upwards [affine_test F G 0] with t h
  rw [zero_smul,sub_zero,rk,rk] at h
  have k := F.finrank_range_add_finrank_ker
  have d := (F-t • G).finrank_range_add_finrank_ker
  omega

theorem channel_small (a : Good r b) :
    ∀ᶠ t in cofinite, finrank ℂ (channelSpace r b (tilt r b t)) ≤ 6 := by
  have sub : channelSpace r b head ≤ a.room.K := by
    rintro _ ⟨L,h,rfl⟩
    obtain ⟨w,m,e⟩ := channel_mem.mp h
    refine ⟨_,active_simult (b := b) m ?_,e⟩
    intro x hx
    rw [e,LinearMap.comp_apply,show head x = 0 from hx,map_zero]
  have inj : Function.Injective (pre head) := by
    intro L M h
    exact LinearMap.ext fun x => LinearMap.congr_fun h (x,0)
  have lo := (Submodule.finrank_mono sub).trans a.room.size
  unfold channelSpace at lo
  rw [← LinearMap.range_domRestrict,LinearMap.finrank_range_of_inj
    (show Function.Injective ((pre head).domRestrict (LinearMap.ker (channelTest r b head))) from
      fun _ _ h => Subtype.ext (inj h))] at lo
  filter_upwards [ker_shrink (X := Operator) (Y := Channel ⧸ channelsOf r b)
      (channelTest r b head) (channelTest r b (rho r b))] with t ht
  have e : channelTest r b (tilt r b t) =
      channelTest r b head - t • channelTest r b (rho r b) := by
    apply LinearMap.ext
    intro L
    change (channelsOf r b).mkQ (L.comp (tilt r b t)) =
      (channelsOf r b).mkQ (L.comp head) - t • (channelsOf r b).mkQ (L.comp (rho r b))
    rw [tilt,LinearMap.comp_sub,LinearMap.comp_smul,map_sub,map_smul]
  unfold channelSpace
  apply (Submodule.finrank_map_le _ _).trans
  rw [e]
  exact ht.trans lo

end Rank41.Extn

#print axioms Rank41.Extn.channel_small
