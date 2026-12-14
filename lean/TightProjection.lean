import LiftRows
import DoubleBound

/-! # Rigidity of the diagonal scalars in the tight case -/

noncomputable section
namespace Rank41.Radial
open Module Matrix Rank41.Incidence
variable {n : ℕ} (r : Radial n)


open Pencil

def ratio (k : Fin n) := r.F.left k r.P / r.F.left k r.X
def exceptional := r.A (vecMulVec r.p r.c) / r.A (vecMulVec r.x r.c)

theorem on_single (k : Fin n) :
    out r.F (Pi.single k 1) = r.F.output k ∧
    r.decode r.P (Pi.single k 1) = r.ratio k • r.F.output k := by
  have m : out r.F (Pi.single k 1) = r.F.output k := by
    change ∑ i, (Pi.single k 1 : Word ℂ (Fin n)) i • r.F.output i = _
    simp [Pi.single_apply]
  have e : r.scale r.P (Pi.single k 1) = r.ratio k • Pi.single k 1 := by
    funext i
    by_cases t : i = k
    · subst i; simp [ratio]
    · simp [t]
  exact ⟨m,by rw [decode,LinearMap.comp_apply,e,map_smul,m]⟩

theorem off_single {k : Fin n} (hk : k ∉ r.I) :
    ∀ i ∈ r.I, (Pi.single k (1 : ℂ) : Word ℂ (Fin n)) i = 0 :=
  fun i hi => Pi.single_eq_of_ne (show i ≠ k from fun e => hk (e ▸ hi)) _

theorem out_diagonal (h : r.Tight) {k : Fin n} (hk : k ∉ r.I) :
    probe r.obs (r.F.output k) ∈ r.diagonal (r.ratio k) := by
  have m := r.probe_pair h _ (r.off_single hk)
  rwa [(r.on_single k).1,(r.on_single k).2,map_smul] at m

theorem off_slope (h : r.Tight) {c : ℂ} {z : V} (a : r.Annihilates c z)
    (k : Fin n) (hk : r.F.left k (vecMulVec (r.theta c) r.y) ≠ 0) :
    r.F.output k *ᵥ z ∈ ray (r.theta c) := by
  have nz : r.F.left k r.P - c * r.F.left k r.X ≠ 0 := by
    simpa only [theta,sub_vecMulVec,smul_vecMulVec,map_sub,map_smul,smul_eq_mul] using hk
  have nx : r.F.left k r.X ≠ 0 := by
    intro b
    exact nz (by rw [b,r.g.pure_respects r.pure k b,mul_zero,sub_zero])
  have ne : r.ratio k - c ≠ 0 := sub_ne_zero.mpr
    (fun t => nz (sub_eq_zero.mpr ((div_eq_iff nx).mp t)))
  have off : k ∉ r.I := fun t => nx (r.silent _ t)
  have m := r.read_test h a _ (r.off_single off)
  rwa [(r.on_single k).1,(r.on_single k).2,← sub_smul,smul_mulVec,Submodule.smul_mem_iff _ ne] at m

theorem full_delta (g : r.Strong) (h : r.Tight) {c : ℂ} (ne : c ≠ r.exceptional) :
    r.delta c = ⊤ := by
  by_contra bad
  obtain ⟨u,hu⟩ : ∃ u, u ∉ r.delta c := by
    by_contra! q
    exact bad (top_unique fun u _ => q u)
  obtain ⟨z,nz,a⟩ := separate_vec hu
  have n : z ≠ 0 := by rintro rfl; exact nz (dotProduct_zero _)
  have az : r.A (vecMulVec (r.theta c) r.y) = 0 := by
    rw [theta,sub_vecMulVec,smul_vecMulVec,map_sub,map_smul,show r.A _ = 0 from r.pure.ap,
      show r.A _ = 0 from r.g.ax,smul_zero,sub_self]
  have t := g.free.line r.correct r.g.toFrame.right_ne n (r.off_slope h a) r.c r.i az
  rw [theta,sub_vecMulVec,smul_vecMulVec,map_sub,map_smul,smul_eq_mul,sub_eq_zero] at t
  exact ne ((eq_div_iff r.g.step).mpr t.symm)

end Rank41.Radial

#print axioms Rank41.Radial.full_delta
