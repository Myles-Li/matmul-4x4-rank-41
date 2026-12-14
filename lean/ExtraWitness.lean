import ExtraExtension

/-! # A witness to the two simultaneous systems -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter

open Poles
variable {r : Radial 40} {s : Split r} {b : V} {B : r.pairSpace} {J : Finset (Fin 40)}


open Minor

def unrestricted (r : Radial 40) (B : r.pairSpace) : Words 40 :=
  fun i => r.F.right i B.val / r.F.left i r.X

theorem Stage.record (p : Stage s b B) (two : r.I.card = 2)
    (allowedH : ∀ x, s.H b B x ∈ allowed r.F (place r s.block J)) :
    ∃ z : restricted r.F (place r s.block J),
      checkBoth r.F (place r s.block J) r.y z = 0 ∧ checkBoth r.F (place r s.block J) b z = 0 ∧
      (∀ x, z.val.1 (r.panel b x) = s.H b B x) ∧ z.val.2.1 = unrestricted r B := by
  classical
  obtain ⟨L,h⟩ := (r.panel b).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr
    (r.panel_inj p.pt.nrm.1))
  let P := (s.H b B).comp L
  have e (x) : P (r.panel b x) = s.H b B x :=
    congrArg (s.H b B) (LinearMap.congr_fun h x)
  let k := place r s.block J
  have v (i : outside k) (x) :
      r.F.right i (P (r.panel b x)) = unrestricted r B i * r.F.left i (r.panel b x) := by
    rw [e]
    exact p.regular two J i x
  choose a n y using fun i : outside k => complete_read P i _ (v i)
  let expand (d : outside k → ℂ) : Words 40 :=
    fun i => if h : i ≠ r.i ∧ i ≠ r.j ∧ i ∉ s.block then d ⟨i,h⟩ else 0
  have value (d : outside k → ℂ) (i : outside k) : expand d i = d i := dif_pos i.property
  let z : restricted r.F k :=
    ⟨(P,unrestricted r B,expand a,expand n),fun M => allowedH (L M)⟩
  have test (c : V) (hc : c = r.y ∨ c = b) : checkBoth r.F k c z = 0 := by
    refine Prod.ext (LinearMap.ext fun M => ?_) (funext fun i => LinearMap.ext fun u => ?_)
    · have m := s.H_row p.pt.g p.pt.ready p.m (L M)
      rcases hc with h|h <;> subst c
      · exact m.1
      exact m.2
    change r.F.right i (P (vecMulVec u c)) -
      (unrestricted r B i * r.F.left i (vecMulVec u c) + expand a i * r.A (vecMulVec u c) +
        expand n i * r.N (vecMulVec u c)) = 0
    rw [value a,value n]
    exact sub_eq_zero.mpr (y i c hc u)
  exact ⟨z,test _ (.inl rfl),test _ (.inr rfl),e,rfl⟩

end Rank41.Extra

#print axioms Rank41.Extra.Stage.record
