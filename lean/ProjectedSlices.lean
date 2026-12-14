import GammaCap
import TwinAxis

/-! # The projected multiplication table as a family of linear maps -/

noncomputable section
namespace Rank41.Radial.Projection
open Module Matrix Rank41.Incidence

open Rank41.Radial Pencil
variable {n : ℕ} {r : Radial n} (P : r.Projection)


def localSlice (B : Mat4) : V →ₗ[ℂ] End ℂ V where
  toFun b := P.π.comp ((pack r.F B).comp (r.surface b))
  map_add' b c := by
    apply LinearMap.ext
    intro a
    change P.π (send r.F (r.surface (b+c) a) B) = P.π (send r.F (r.surface b a) B) +
      P.π (send r.F (r.surface c a) B)
    rw [surface_apply,vecMulVec_add,map_add,send_add,map_add,surface_apply,surface_apply]
  map_smul' t b := by
    apply LinearMap.ext
    intro a
    change P.π (send r.F (r.surface (t • b) a) B) = t • P.π (send r.F (r.surface b a) B)
    rw [surface_apply,vecMulVec_smul,map_smul,send_smul,map_smul,surface_apply]

def allSlices : Mat4 →ₗ[ℂ] V →ₗ[ℂ] End ℂ V where
  toFun := P.localSlice
  map_add' B C := by
    apply LinearMap.ext
    intro b
    apply LinearMap.ext
    intro a
    change P.π (send r.F (r.surface b a) (B+C)) = P.π (send r.F (r.surface b a) B) +
      P.π (send r.F (r.surface b a) C)
    rw [map_add,map_add]
  map_smul' t B := by
    apply LinearMap.ext
    intro b
    apply LinearMap.ext
    intro a
    change P.π (send r.F (r.surface b a) (t • B)) = t • P.π (send r.F (r.surface b a) B)
    rw [map_smul,map_smul]

def slices : perp r.y →ₗ[ℂ] V →ₗ[ℂ] V →ₗ[ℂ] End ℂ V where
  toFun z := P.allSlices.comp (rowOuter z.val)
  map_add' z w := by
    apply LinearMap.ext
    intro u
    change P.allSlices (vecMulVec (z.val + w.val) u) = P.allSlices (vecMulVec z.val u) +
      P.allSlices (vecMulVec w.val u)
    rw [add_vecMulVec,map_add]
  map_smul' t z := by
    apply LinearMap.ext
    intro u
    change P.allSlices (vecMulVec (t • z.val) u) = t • P.allSlices (vecMulVec z.val u)
    rw [smul_vecMulVec,map_smul]

theorem slices_apply (z : perp r.y) (u b a : V) :
    P.slices z u b a = P.π (send r.F (r.surface b a) (vecMulVec z.val u)) := rfl

variable {z : perp r.y} {u v : V}

theorem slice_zero (g : r.Covered) (al : r.Aligned z u v) {b} (bz : b ⬝ᵥ z.val = 0) (a : V) :
    P.slices z u b a = 0 ↔ send r.F (r.surface b a) (vecMulVec z.val u) ∈ r.realWords :=
  P.detects _ (r.slot_feeds g bz ⟨u,v,al⟩ a)

theorem slice_full (o : r.Regular) (size : n ≤ 40) (g : r.Covered)
    (nz : z ≠ 0) (nu : u ≠ 0) (al : r.Aligned z u v) (D : Submodule ℂ V)
    (l : ∀ b, b ⬝ᵥ z.val = 0 → ∀ a, P.slices z u b a ∈ D) : D = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨M,rfl⟩ := P.onto o size g nz nu al x
  have e : r.adjust M.val = M.val := by
    rw [adjust_eq,show r.A M.val = 0 from loses M _ r.g.ax,
      show r.N M.val = 0 from loses M _ r.g.nx,zero_smul,zero_smul,sub_zero,sub_zero]
  have q : M.val = ∑ i : Fin 4, vecMulVec (Pi.single i 1) (vecMul (Pi.single i 1) M.val) := by
    ext i j
    simp [Matrix.sum_apply,vecMulVec_apply,Pi.single_apply]
  have b := congrArg r.adjust q
  rw [e,map_sum] at b
  change (P.π.comp (pack r.F (vecMulVec z.val u))) M.val ∈ D
  rw [b,map_sum]
  apply D.sum_mem
  intro i _
  exact l _ (by rw [← dotProduct_mulVec,kill_z M,dotProduct_zero]) _

end Rank41.Radial.Projection

#print axioms Rank41.Radial.Projection.slice_zero
#print axioms Rank41.Radial.Projection.slice_full
