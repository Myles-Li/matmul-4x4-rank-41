import ExtnClosed

/-! # Specializing a square without adding coordinates -/

noncomputable section
namespace Rank41.Extn
open Module Matrix Rank41.Incidence

open Radial Motion Pencil Filter Topology
variable {n : ℕ} {r : Radial n} {b : V}


def tiltedPair (r : Radial n) (b : V) :
    (ℂ × ℂ × Words n) →ₗ[ℂ] T →ₗ[ℂ] V × Channel where
  toFun z := (z.1 • head - z.2.1 • rho r b).prod (pulseMap r b z.2.2)
  map_add' x y := by
    simp only [Prod.fst_add,Prod.snd_add,add_smul,map_add]
    rw [add_sub_add_comm]; rfl
  map_smul' c x := by
    simp only [Prod.smul_fst,Prod.smul_snd,map_smul,RingHom.id_apply,smul_eq_mul,mul_smul]
    apply LinearMap.ext
    intro z
    apply Prod.ext
    · change c • (x.1 • head z) - c • (x.2.1 • rho r b z) =
        c • (x.1 • head z - x.2.1 • rho r b z)
      exact (smul_sub _ _ _).symm
    rfl

def bounded (r : Radial n) (b : V) (S : Submodule ℂ (Words n)) (t : ℂ) (u : Words n) :=
  u ∈ S ∧ rk (pulseMap r b u) ≤ 1 ∧ rk ((tilt r b t).prod (pulseMap r b u)) ≤ 4

theorem bounded_closed (S : Submodule ℂ (Words n)) :
    IsClosed {p : ℂ × Words n | bounded r b S p.1 p.2} := by
  have h := (rank_closed (tiltedPair r b) 4).preimage
    ((continuous_const (y := (1:ℂ))).prodMk (continuous_id (X := ℂ × Words n)))
  change IsClosed {p : ℂ × Words n | rk (tiltedPair r b (1,p)) ≤ 4} at h
  have eq (p : ℂ × Words n) :
      tiltedPair r b (1,p) = (tilt r b p.1).prod (pulseMap r b p.2) := by
    change ((1:ℂ) • head - p.1 • rho r b).prod (pulseMap r b p.2) = _
    rw [one_smul];rfl
  simp only [eq] at h
  exact (S.closed_of_finiteDimensional.preimage continuous_snd).inter
    (((rank_closed (pulseMap r b) 1).preimage continuous_snd).inter h)

theorem bounded_scale {S : Submodule ℂ (Words n)} {t : ℂ} {u : Words n}
    (c : ℂ) (m : bounded r b S t u) : bounded r b S t (c • u) := by
  unfold bounded
  rw [map_smul]
  refine ⟨S.smul_mem c m.1,le_trans (rk_mono ?_) m.2.1,le_trans (rk_mono ?_) m.2.2⟩
  · intro x h
    rw [LinearMap.smul_apply,h,smul_zero]
  intro x h
  exact Prod.ext (show tilt r b t x = 0 from congrArg Prod.fst h) (by
    change c • pulseMap r b u x = 0
    rw [show pulseMap r b u x = 0 from congrArg Prod.snd h,smul_zero])

theorem small_origin {u : Words n} (h : u ∈ active r)
    (k : rk ((tilt r b 0).prod (pulseMap r b u)) ≤ 4) : u ∈ moving r b 0 := by
  let D := (tilt r b 0).prod (pulseMap r b u)
  have eq : tilt r b 0 = head := by rw [tilt,zero_smul,sub_zero]
  have onto : Function.Surjective (tilt r b 0) := by rw [eq]; exact fun x => ⟨(x,0),rfl⟩
  have a := (tilt r b 0).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,dimV] at a
  have m : LinearMap.ker D ≤ LinearMap.ker (tilt r b 0) :=
    fun _ e => LinearMap.mem_ker.mpr (congrArg Prod.fst (LinearMap.mem_ker.mp e))
  have d : rk D + finrank ℂ (LinearMap.ker D) = finrank ℂ T := D.finrank_range_add_finrank_ker
  have z := Submodule.eq_of_le_of_finrank_le m (by change rk D ≤ 4 at k;omega)
  exact ⟨h,fun x p => congrArg Prod.snd (LinearMap.mem_ker.mp (z.ge (LinearMap.mem_ker.mpr p)))⟩

end Rank41.Extn

#print axioms Rank41.Extn.bounded_closed
#print axioms Rank41.Extn.small_origin
