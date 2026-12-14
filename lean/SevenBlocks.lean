import SevenAtom

/-! # Recovering the physical matrix from an elementary map -/

noncomputable section
namespace Rank41.Seven
open Module Matrix Rank41.Incidence Rank41.Radial
open Pencil Restriction Twv

variable {C : Submodule ℂ (End ℂ V)} {y : V}

variable {r : Radial 40} {m : Model C y}

namespace Presentation
variable (p : Presentation r m)

theorem assembled_atom (l : X →ₗ[ℂ] ℂ) (M : firstSlot r) (x : X) :
    m.assembled (p.response (l.smulRight M)) x =
      blocks r.F M.val (p.s.comp (m.p (m.representative l x))) := by
  have e (j : Fin 4) : p.response (l.smulRight M) (m.action.op j x) =
      readAt r.F M.val (p.s (m.p (m.representative l x) (axis j))) := by
    rw [p.response_at]
    conv_rhs => rw [← coord_sum (m.p _ _),map_sum,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [LinearMap.smulRight_apply,m.scalar_two,Submodule.coe_smul,map_smul,
      map_smul,map_smul,decodeAt_eq,readAt_eq]
    rfl
  ext j k
  exact congrFun (e j) k

theorem assemble_zero (M : firstSlot r) : m.assembled (p.response (m.trace.smulRight M)) m.z = 0 := by
  have t : m.representative m.trace = LinearMap.id :=
    m.rep_unique (fun _ _ => rfl) (fun _ => rfl)
  rw [p.assembled_atom,t,LinearMap.id_apply,m.zero]
  ext i j
  simp [blocks,decodeRow]

end Presentation

end Rank41.Seven

#print axioms Rank41.Seven.Presentation.assembled_atom
#print axioms Rank41.Seven.Presentation.assemble_zero
