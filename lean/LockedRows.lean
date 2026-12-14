import SaturatedPanel
import NodePlane

/-! # A fixed error space has fixed row projections -/

noncomputable section
namespace Rank41.Radial
open Module Matrix Rank41.Incidence
variable {n : ℕ} (r : Radial n)

open Restriction Pencil


def rectangles (D : Submodule ℂ Mat4) : Submodule ℂ V where
  carrier := {x | ∀ z : V, vecMulVec z x ∈ D}
  zero_mem' := fun z => by rw [vecMulVec_zero]; exact D.zero_mem
  add_mem' := fun a b z => by rw [vecMulVec_add]; exact D.add_mem (a z) (b z)
  smul_mem' := fun c _ a z => by rw [vecMulVec_smul]; exact D.smul_mem _ (a z)

def locked (D : Submodule ℂ Mat4) : Submodule ℂ V where
  carrier := {z | ∀ M ∈ D, vecMul z M ∈ rectangles D}
  zero_mem' := fun M _ => by rw [zero_vecMul]; exact (rectangles D).zero_mem
  add_mem' := fun a b M m => by rw [add_vecMul]; exact (rectangles D).add_mem (a M m) (b M m)
  smul_mem' := fun c _ a M m => by rw [smul_vecMul]; exact (rectangles D).smul_mem _ (a M m)

def fixedWalls (F : Square ℂ (Fin n)) (p : Set (Finset (Fin n)) × Fin n) :=
  (locked (orthMat (fromMasks F p.1))).comap (entries (F.left p.2)).mulVecLin

theorem obs_probe (A : LabelRead) (y : V) (M : Mat4) :
    vecMul (entries A *ᵥ y) M = probe (evalCol A y) M := by
  funext i
  change (entries A *ᵥ y) ⬝ᵥ (fun j => M j i) = A (vecMulVec (fun j => M j i) y)
  rw [read_outer,dotProduct_comm]

variable {r} (h : r.Saturated)
include h

theorem Saturated.rectangles_eq : rectangles r.J = r.W := by
  refine le_antisymm ?_ (fun _ hw z => r.vertical_in_J h.cov hw z)
  intro w m
  have t := (h.observes (m r.d)).1
  rwa [probe_outer,show r.obs r.d = 1 from r.g.ad,one_smul] at t

theorem Saturated.locks (o : Outside (fixedWalls r.F) r.y) :
    cols (entries r.A) ⊔ cols (entries r.N) ≤ locked r.J := by
  have d : orthMat (fromMasks r.F r.spectrum) = r.J := by rw [← h.frozen,firstPanel,orthMat_twice]
  have l (i) (u : entries (r.F.left i) *ᵥ r.y ∈ locked r.J) :
      cols (entries (r.F.left i)) ≤ locked r.J := by
    have m := o (r.spectrum,i)
    change r.y ∈ (locked (orthMat (fromMasks r.F r.spectrum))).comap
      (entries (r.F.left i)).mulVecLin → _ at m
    simp only [fixedWalls,d] at m
    rintro _ ⟨z,rfl⟩
    exact (m u).ge (show z ∈ (⊤ : Submodule ℂ V) from Submodule.mem_top)
  apply sup_le
  · apply l
    intro M m
    rw [obs_probe,h.rectangles_eq]
    exact (h.observes m).1
  · apply l
    intro M m
    rw [obs_probe,h.rectangles_eq]
    exact (h.observes m).2

theorem Saturated.small (o : Outside (fixedWalls r.F) r.y) :
    finrank ℂ r.pairSpace ≤ 3 * finrank ℂ r.W := by
  have t : r.delta r.exceptional ≤ r.W := by
    rintro _ ⟨w,rfl⟩
    have u : entries r.A *ᵥ r.c ∈ locked r.J :=
      h.locks o (Submodule.mem_sup_left (cols_mem _ _))
    have p := u _ (r.from_E w.property)
    rw [h.rectangles_eq,obs_probe,map_sub,probe_outer,probe_outer] at p
    let x := r.A (vecMulVec r.x r.c)
    let a := r.A (vecMulVec r.p r.c)
    change a • w.val.1 - x • w.val.2 ∈ r.W at p
    change w.val.2 - (a / x) • w.val.1 ∈ r.W
    apply (r.W.smul_mem_iff (show x ≠ 0 from r.g.step)).mp
    rw [smul_sub,smul_smul,mul_div_cancel₀ _ (show x ≠ 0 from r.g.step)]
    simpa only [neg_sub] using r.W.neg_mem p
  exact (r.dim_delta _).trans (Nat.mul_le_mul_left _ (Submodule.finrank_mono t))

theorem Saturated.narrow (o : Outside (fixedWalls r.F) r.y) (f : r.BroadColumns) :
    finrank ℂ r.H ≤ finrank ℂ r.W := by
  apply Submodule.finrank_mono
  intro u hu
  obtain ⟨v,hv⟩ := (r.H_mem u).mp hu
  obtain ⟨z,hz⟩ := dot_form r.q
  have k : z ∈ locked r.J := h.locks o (f.ge Submodule.mem_top)
  have q := k _ (r.from_E hv)
  rw [h.rectangles_eq,vecMul_sub,vecMul_vecMulVec,vecMul_vecMulVec,
    dotProduct_comm z r.p,dotProduct_comm z r.x,← hz,← hz,r.pure.qx,zero_smul,sub_zero] at q
  exact (r.W.smul_mem_iff r.pure.qp).mp q

end Rank41.Radial

#print axioms Rank41.Radial.Saturated.small
#print axioms Rank41.Radial.Saturated.narrow
