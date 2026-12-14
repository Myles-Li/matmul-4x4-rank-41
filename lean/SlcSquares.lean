import TwvKernel
import SlcSurjective

/-! # Polarized squares on a single ten-dimensional section -/

noncomputable section
namespace Rank41.Slc
open Module Matrix Rank41.Incidence Motion Extn Radial Pencil Twv

variable {n : ℕ} {r : Radial n} {s : Section r}

def piece (M : Mat4) : V →ₗ[ℂ] ArraySpace where
  toFun u := (dotLeft u).smulRight M
  map_add' u v := by
    apply LinearMap.ext
    intro x
    change ((u+v) ⬝ᵥ x) • M = (u ⬝ᵥ x) • M + (v ⬝ᵥ x) • M
    rw [add_dotProduct,add_smul]
  map_smul' t u := by
    apply LinearMap.ext
    intro x
    change ((t • u) ⬝ᵥ x) • M = t • ((u ⬝ᵥ x) • M)
    rw [smul_dotProduct,smul_eq_mul,mul_smul]

theorem piece_eq (M : Mat4) (u x : V) : piece M u x = (u ⬝ᵥ x) • M := rfl

theorem full {L : Submodule ℂ Mat4} {B : Submodule ℂ ArraySpace}
    (h : ∀ M ∈ L, ∀ u, piece M u ∈ B) : 4 * finrank ℂ L ≤ finrank ℂ B := by
  let f := LinearMap.compRight ℂ L.subtype (M := V)
  have inj : Function.Injective f := by
    intro u v e
    exact LinearMap.ext fun x => Subtype.ext (LinearMap.congr_fun e x)
  have sub : LinearMap.range f ≤ B := by
    rintro _ ⟨u,rfl⟩
    let e := fun i : Fin 4 => (Pi.single i 1 : V)
    have eq : f u = ∑ i : Fin 4, piece (u (e i)).val (e i) := by
      apply LinearMap.ext
      intro x
      rw [LinearMap.sum_apply]
      change (u x).val = _
      conv_lhs => rw [← coord_sum x,map_sum]
      simp [piece_eq,e]
    rw [eq]
    exact B.sum_mem fun i _ => h _ (u (e i)).property _
  have d := Submodule.finrank_mono sub
  rw [LinearMap.finrank_range_of_inj inj,finrank_linearMap,dimV] at d
  exact d

end Rank41.Slc

#print axioms Rank41.Slc.full
