import SevenResponse

/-! # Counting constraints tested on the linear part -/

noncomputable section
namespace Rank41.Seven
open Module Matrix Rank41.Incidence Rank41.Radial
open Pencil Restriction Twv

variable {C : Submodule ℂ (End ℂ V)} {y : V}

namespace Model
variable (m : Model C y)

/-- The equations tested just on the four-dimensional linear part. -/
def weak (r : Radial 40) : Submodule ℂ (Source r) :=
  (LinearMap.range (m.reduce.lcomp ℂ V)).comap (m.evaluation (firstSlot r))

theorem weak_iff {r : Radial 40} {f : Source r} :
    f ∈ m.weak r ↔ ∀ a, m.evaluation (firstSlot r) f (m.linearPart a) = 0 := by
  constructor
  · rintro ⟨h,e⟩ a
    have k : m.linearPart a ∈ LinearMap.ker m.reduce := m.self_annihilator.le ⟨_,rfl⟩
    rw [← e]
    exact (congrArg h (LinearMap.mem_ker.mp k)).trans (map_zero _)
  intro q
  obtain ⟨u,h⟩ := Extn.factor_ker m.reduce (m.evaluation (firstSlot r) f) (by
    intro x j
    obtain ⟨a,rfl⟩ := m.self_annihilator.ge (LinearMap.mem_ker.mpr j)
    exact q a)
  exact ⟨u,LinearMap.ext (fun x => (h x).symm)⟩

theorem weak_dim (r : Radial 40) :
    finrank ℂ ((m.weak r).map (m.evaluation (firstSlot r))) ≤ 16 := by
  have p : (m.weak r).map (m.evaluation (firstSlot r)) ≤
      LinearMap.range (m.reduce.lcomp ℂ V) := by
    rintro _ ⟨f,h,rfl⟩
    exact h
  exact (Submodule.finrank_mono p).trans ((m.reduce.lcomp ℂ V).finrank_range_le.trans
    (by rw [finrank_linearMap,dimV]))

def constant (r : Radial 40) : firstSlot r →ₗ[ℂ] Target where
  toFun M := M.val.mulVecLin.comp m.reduce
  map_add' M N := LinearMap.ext (fun x => add_mulVec M.val N.val (m.reduce x))
  map_smul' a M := LinearMap.ext (fun x => smul_mulVec a M.val (m.reduce x))

theorem constant_eq {r : Radial 40} (M : firstSlot r) :
    m.evaluation (firstSlot r) (m.trace.smulRight M) = m.constant r M := by
  have t : m.representative m.trace = LinearMap.id :=
    m.rep_unique (fun _ _ => rfl) (fun _ => rfl)
  apply LinearMap.ext
  intro x
  rw [m.eval_atom,t];rfl

theorem constant_rank (r : Radial 40) :
    finrank ℂ (LinearMap.range (m.constant r)) = 14 := by
  have l : Function.Injective (m.constant r) := by
    intro M N h
    apply Subtype.ext
    apply Matrix.mulVec_injective
    funext v
    obtain ⟨x,rfl⟩ := LinearMap.range_eq_top.mp m.reduce_full v
    exact LinearMap.congr_fun h x
  rw [LinearMap.finrank_range_of_inj l,first_dim]

end Model

end Rank41.Seven

#print axioms Rank41.Seven.Model.weak_iff
#print axioms Rank41.Seven.Model.constant_rank
