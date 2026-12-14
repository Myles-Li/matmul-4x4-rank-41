import SevenPrescribe

/-! # Two evaluations of the kernel of a linear system -/

noncomputable section
namespace Rank41.Seven
open Module Matrix Rank41.Incidence Rank41.Radial
open Pencil Restriction Twv


theorem switch_rank {A B D : Type}
    [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [AddCommGroup D] [Module ℂ D] [FiniteDimensional ℂ D]
    (S : Submodule ℂ A) (f : A →ₗ[ℂ] B) (g : A →ₗ[ℂ] D) :
    finrank ℂ (S.map f) + finrank ℂ ((S ⊓ LinearMap.ker f).map g) =
    finrank ℂ (S.map g) + finrank ℂ ((S ⊓ LinearMap.ker g).map f) := by
  have x := balance S f
  have y := balance S g
  have a := balance (S ⊓ LinearMap.ker f) g
  have b := balance (S ⊓ LinearMap.ker g) f
  rw [inf_right_comm] at b
  exact (show ∀ a b c d u v w z : ℕ, a+u=z → c+v=z → b+w=u → d+w=v →
    a+b=c+d by intros;omega) _ _ _ _ _ _ _ _ x y a b
variable {C : Submodule ℂ (End ℂ V)} {y : V}

namespace Model
variable (m : Model C y)

variable {L : Submodule ℂ Mat4} {v : V}

abbrev solutions (L : Submodule ℂ Mat4) := LinearMap.ker (m.evaluation L)

def testAt (L : Submodule ℂ Mat4) (x : X) : (X →ₗ[ℂ] L) →ₗ[ℂ] Mat4 :=
  L.subtype.comp (LinearMap.applyₗ x)

theorem solution_rank (full : FullColumn L) {x : X} (e : m.action.Eigen v x) (n : x ≠ 0) :
    finrank ℂ ((m.solutions L).map (testAt L x)) + 4 = finrank ℂ L := by
  have nv : v ≠ 0 := by
    intro z
    have a := m.eigen_at e y
    rw [m.unit,z,dotProduct_zero,zero_smul] at a
    exact n a
  have eq : (m.solutions L).map (testAt L x) =
      (LinearMap.ker ((atCol v).domRestrict L)).map L.subtype := by
    apply le_antisymm
    · rintro _ ⟨f,k,rfl⟩
      refine ⟨f x,?_,rfl⟩
      change (f x).val *ᵥ v = 0
      rw [← m.local_eval f e,LinearMap.mem_ker.mp k];rfl
    rintro _ ⟨M,u,rfl⟩
    obtain ⟨f,b,h⟩ := m.eval_at full e n (M := M) u
    exact ⟨f,b,congrArg Subtype.val h⟩
  have a := ((atCol v).domRestrict L).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (show Function.Surjective ((atCol v).domRestrict L) from
    full v nv),finrank_top,dimV] at a
  rw [eq,Submodule.finrank_map_subtype_eq,Nat.add_comm]
  exact a

end Model

end Rank41.Seven

#print axioms Rank41.Seven.switch_rank
#print axioms Rank41.Seven.Model.solution_rank
