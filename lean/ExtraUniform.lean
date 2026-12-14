import ExtraShift

/-! # Extending equal normalized readings to the full first slot -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter

open Poles
variable {r : Radial 40} {s : Split r} {b : V} {B : r.pairSpace} {J : Finset (Fin 40)}


open Minor

def Uniform (r : Radial 40) (b : V) := ∀ i j, sample r b i = sample r b j →
  ∀ M : Mat4, r.A M = 0 → r.N M = 0 → read r M i = read r M j

theorem uniform_general (r : Radial 40) : ∃ W, General W ∧ ∀ b, W b → Uniform r b := by
  let f (ij : Fin 40 × Fin 40) : Mat4 →ₗ[ℂ] ℂ :=
    ((LinearMap.proj ij.1).comp (read r)) - ((LinearMap.proj ij.2).comp (read r))
  let L (ij : Fin 40 × Fin 40) : V →ₗ[ℂ] V →ₗ[ℂ] ℂ :=
    { toFun b := (f ij).comp (r.surface b)
      map_add' := by
        intro a b; apply LinearMap.ext; intro v
        simp only [LinearMap.comp_apply,LinearMap.add_apply,surface_apply,vecMulVec_add,map_add]
      map_smul' := by
        intro t b; apply LinearMap.ext; intro v
        simp only [LinearMap.comp_apply,LinearMap.smul_apply,surface_apply,vecMulVec_smul,map_smul,RingHom.id_apply] }
  let I := {ij : Fin 40 × Fin 40 // L ij ≠ 0}
  let P : V → Prop := fun _ => True
  have q : General P := ⟨⟨0,trivial⟩,fun _ _ _ => Eventually.of_forall fun _ => trivial⟩
  refine ⟨_,q.avoid (fun i : I => LinearMap.ker (L i.val))
    (fun i e => i.property (LinearMap.ker_eq_top.mp e)),?_⟩
  intro b h i j m M a n
  have z : L (i,j) b = 0 := by
    apply LinearMap.ext
    intro v
    have q := LinearMap.congr_fun m (v,0,0)
    change read r (r.panel b (v,0,0)) i = read r (r.panel b (v,0,0)) j at q
    rw [panel_apply] at q
    simp only [zero_smul,add_zero] at q
    exact sub_eq_zero.mpr q
  apply sub_eq_zero.mp
  change f (i,j) M = 0
  have e : r.adjust M = M := by rw [adjust_eq,a,n,zero_smul,zero_smul,sub_zero,sub_zero]
  rw [← e,sum_columns M,map_sum,map_sum]
  apply Finset.sum_eq_zero
  intro t _
  have u : L (i,j) = 0 := by_contradiction fun n => h.2 ⟨(i,j),n⟩ z
  exact LinearMap.congr_fun (LinearMap.congr_fun u (Pi.single t 1)) (M *ᵥ Pi.single t 1)


end Rank41.Extra

#print axioms Rank41.Extra.uniform_general
