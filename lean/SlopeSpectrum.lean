import SlopeWeight

/-! # Only finitely many inner lines can support pure tensors -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r} (d : Chart t)


def purePoints (t : Twv.Frame r) : Set V :=
  {z | r.y ⬝ᵥ z = 1 ∧ ∃ u : Datum 40, u ≠ 0 ∧ rowTerm z u ∈ t.pool}

namespace Chart

include d in
theorem finite_points : (purePoints t).Finite := by
  let _ := tensor_finite (n := 40)
  let _ := finite_VHom (X := Tensor 40)
  let _ := Module.addCommMonoidToAddCommGroup ℂ (M := ↥(third t))
  let _ := finite_part (third t)
  let _ (i : Fin 4) : Finite (d.move (Seven.axis i)).Eigenvalues :=
    (d.move (Seven.axis i)).finite_hasEigenvalue.to_subtype
  have p (z : purePoints t) (i : Fin 4) :
      (d.move (Seven.axis i)).HasEigenvalue (z.val i) := by
    obtain ⟨e,u,n,h⟩ := z.property
    obtain ⟨v,k,j⟩ := d.pure_weight e n h
    have a := j (Seven.axis i)
    simp only [Seven.axis,single_dotProduct,one_mul] at a
    exact End.hasEigenvalue_of_hasEigenvector (x := v) ⟨End.mem_eigenspace_iff.mpr a,k⟩
  let f : purePoints t → ∀ i, (d.move (Seven.axis i)).Eigenvalues :=
    fun z i => ⟨_,p z i⟩
  exact Finite.of_injective f fun a b e =>
    Subtype.ext (funext fun i => congrArg Subtype.val (congrFun e i))

end Chart

end Rank41.Ten

#print axioms Rank41.Ten.Chart.finite_points
