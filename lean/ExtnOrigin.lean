import ExtnRotate

/-! # The original fiber of the moving spaces -/

noncomputable section
namespace Rank41.Extn
open Module Matrix Rank41.Incidence

open Radial Motion Pencil Filter Topology
variable {n : ℕ} {r : Radial n} {b : V}


theorem base_column (a : Good r b) {u : Words n} (m : u ∈ moving r b 0)
    (nu : u ≠ 0) :
    ∃ B ∈ r.onPlane b, B ≠ 0 ∧ diagonal (reads r b) u = r.shot b B := by
  have thin (x : T) (hx : x.1 = 0) : diagonal (reads r b) u x ∈ r.thin b :=
    energy_zero a (diag_active a.cov _ _ _) (m.2 x (by rw [tilt_apply,hx,zero_smul,sub_zero]))
  have h := thin (radial 1 0) rfl
  have k := thin (radial 0 1) rfl
  obtain ⟨B,yB,e⟩ := r.in_real.mp h.1
  obtain ⟨C,yC,f⟩ := r.in_real.mp k.1
  have bB : vecMul b B = 0 := by
    have g := LinearMap.mem_ker.mp h.2
    rwa [← e,lateral,LinearMap.comp_apply,r.splitWord_eq,atRow_apply] at g
  have bC : vecMul b C = 0 := by
    have g := LinearMap.mem_ker.mp k.2
    rwa [← f,lateral,LinearMap.comp_apply,r.splitWord_eq,atRow_apply] at g
  have rel (i : Fin n) (hi : i ∉ r.I) : r.F.right i B = u i := by
    have t := congrFun e i
    rw [send_apply,diagonal_apply,reads_apply,panel_unit,mul_comm (u i)] at t
    exact mul_left_cancel₀ (r.active_nonzero i hi) t
  have d (x : T) : diagonal (reads r b) u x = send r.F (r.panel b x) B := by
    funext i
    rw [diagonal_apply,reads_apply,send_apply,mul_comm]
    by_cases hi : i ∈ r.I
    · rw [r.panel_off a.cov _ _ i (r.silent _ hi),zero_mul,zero_mul]
    rw [rel i hi]
  have P : r.panel b (radial 0 1) = r.P := by
    rw [panel_apply]
    change r.surface b 0 + ((0:ℂ) • r.X + (1:ℂ) • r.P) = r.P
    rw [map_zero,one_smul,zero_smul,zero_add,zero_add]
  rw [d,P] at f
  let B' : r.pairSpace := ⟨B,(r.pair_mem _).mpr ⟨C,f⟩⟩
  have mate : r.mate B' = C := r.xinj ((r.mate_eq B').trans f.symm)
  refine ⟨B',r.onPlane_iff.mpr ⟨bB,by rw [mate,bC]⟩,?_,LinearMap.ext d⟩
  intro z
  have bz : B = 0 := congrArg Subtype.val z
  apply nu
  funext i
  by_cases hi : i ∈ r.I
  · exact m.1 i hi
  rw [← rel i hi,bz,map_zero];rfl

theorem base_pulse (a : Good r b) {u : Words n} (m : u ∈ moving r b 0)
    (nu : u ≠ 0) : pulse r b u ≠ 0 := by
  obtain ⟨B,h,k,d⟩ := base_column a m nu
  unfold pulse
  rw [d]
  exact a.ne h k

theorem pulse_faithful (a : Good r b) {u : Words n} (m : u ∈ active r)
    (z : pulse r b u = 0) : u = 0 := by
  by_contra h
  exact base_pulse a (u := u) ⟨m,fun x _ => LinearMap.congr_fun z x⟩ h z

end Rank41.Extn

#print axioms Rank41.Extn.base_column
#print axioms Rank41.Extn.pulse_faithful
