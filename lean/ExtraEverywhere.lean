import ExtraFindRows

/-! # Independent before deletion and dependent afterwards -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter

open Poles
variable {r : Radial 40} {s : Split r} {b : V} {B : r.pairSpace} {J : Finset (Fin 40)}


open Minor

theorem Point.clear_all (p : Point r s b) (m : B ∈ r.onPlane b) (nb : B ≠ 0) :
    LinearIndependent ℂ (squares r b) := by
  have h := Twv.balance (blends ⊤) (weighted r b B)
  rw [p.embed m nb] at h
  have u : blends ⊤ ⊓ LinearMap.ker (weighted r b B) = ⊥ :=
    Submodule.finrank_eq_zero.mp (Nat.add_left_cancel (h.trans (Nat.add_zero _).symm))
  rw [Fintype.linearIndependent_iff]
  intro c e
  have z : ∑ q, c q • term q ∈ blends ⊤ ⊓ LinearMap.ker (weighted r b B) := by
    refine ⟨Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _
      (blend_mem Submodule.mem_top _)),LinearMap.mem_ker.mpr ?_⟩
    funext i
    rw [weighted_at,map_sum]
    simp_rw [map_smul]
    have k (q : Poles.Pair) : sumQuad (sample r b) (term q) i = 2 * squares r b q i :=
      sumQuad_blend _ _ _ _
    have y := congrFun e i
    simp only [Finset.sum_apply,Pi.smul_apply,Pi.zero_apply,smul_eq_mul] at y
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,k,mul_left_comm (c _) (2:ℂ)]
    rw [← Finset.mul_sum,y,mul_zero,mul_zero]
    rfl
  rw [u,Submodule.mem_bot] at z
  exact Fintype.linearIndependent_iff.mp independent_terms _ z

namespace Arc
variable (f : Arc s)

theorem full_squares : ∀ᶠ t : ℂ in cofinite, LinearIndependent ℂ (squares r (f.a+t • f.b)) := by
  let w (t : ℂ) := squares r (f.a+t • f.b)
  have a (i) : Runs (fun t => w t i) (price i) (squares r f.b i) := f.squares_runs i
  obtain ⟨t,h⟩ := leading_free (p := w) a (f.inf.clear_all f.base f.nv)
  exact regular_independence (p := w) a h

theorem everywhere (fp : Outside (flatWall r.F) r.y) (fq : Outside (fillWall r.F) r.y)
    (peak : Peak r f.b) (e : Eligible (entries r.A) (entries r.N)) (t : ℂ) :
    outsideQuads s (f.a+t • f.b) ≠ ⊥ := by
  intro h
  have che := f.cheap pair_card (p := fun t => squares r (f.a+t • f.b)) (d := price)
    f.squares_runs (fun a => s.square f.trial (f.finite a)) ⟨t,free_squares h⟩
  exact (by decide : ¬33 ≤ 28) ((f.expensive fp fq peak e che).trans wt_sum.le)

end Arc

end Rank41.Extra

#print axioms Rank41.Extra.Arc.full_squares
#print axioms Rank41.Extra.Arc.everywhere
