import TwvFlatLift

/-! # A stable subspace of zero-correction coefficients -/

noncomputable section
namespace Rank41.Twv
open Module Matrix Rank41.Incidence Rank41.Radial
variable {n : ℕ} {r : Radial n}


structure Band (r : Radial n) extends Frame r where
  two : r.I.card = 2
  no : ¬ r.HasPair
  wide : Wide r.F r.y
  J : Two →ₗ[ℂ] r.pairSpace
  inj : Function.Injective J
  stable : toFrame.Stable
  eq : LinearMap.range J = LinearMap.ker toFrame.res

namespace Band
variable (b : Band r)

def row : Two →ₗ[ℂ] Datum n := b.toFrame.base.comp b.J

theorem row_inj : Function.Injective b.row := b.toFrame.base_inj.comp b.inj

theorem flat (x : Two) : b.toFrame.res (b.J x) = 0 := by
  rw [← LinearMap.mem_ker,← b.eq]
  exact ⟨x,rfl⟩

theorem plain (x : Two) : Plain r.F r.i r.j (b.row x) :=
  (b.toFrame.plain_iff _).mpr (b.stable _ (b.flat x))

def retract : r.pairSpace →ₗ[ℂ] Two :=
  (b.J.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr b.inj)).choose

theorem retract_J (x : Two) : b.retract (b.J x) = x :=
  LinearMap.congr_fun
    (b.J.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr b.inj)).choose_spec x

def action : V →ₗ[ℂ] End ℂ Two where
  toFun c := b.retract.comp ((b.toFrame.A c).comp b.J)
  map_add' := fun c d => by
    apply LinearMap.ext
    intro x
    simp only [map_add,LinearMap.comp_apply,LinearMap.add_apply]
  map_smul' := fun z c => by
    apply LinearMap.ext
    intro x
    simp only [map_smul,LinearMap.comp_apply,LinearMap.smul_apply,RingHom.id_apply]

theorem action_eq (c : V) (x : Two) :
    b.J (b.action c x) = b.toFrame.A c (b.J x) := by
  have h : b.toFrame.A c (b.J x) ∈ LinearMap.range b.J := by
    rw [b.eq,LinearMap.mem_ker]
    exact b.stable _ (b.flat x) c
  obtain ⟨u,hu⟩ := h
  change b.J (b.retract _) = _
  rw [LinearMap.comp_apply,← hu,b.retract_J]

theorem action_y (x : Two) : b.action r.y x = 0 :=
  b.inj (by rw [b.action_eq,b.toFrame.read_y,map_zero])

theorem action_b (x : Two) : b.action b.b x = x :=
  b.inj (by rw [b.action_eq,b.toFrame.normalized])

theorem action_ok (x : Two) : Compatible r.F r.i r.j (b.row.comp (b.action.flip x)) := by
  have e : b.row.comp (b.action.flip x) = b.toFrame.field (b.J x) := by
    apply LinearMap.ext
    intro c
    change b.toFrame.base (b.J (b.action c x)) = _
    rw [b.action_eq,b.toFrame.field_eq]
  rw [e]
  exact b.toFrame.field_ok b.two _

end Band

end Rank41.Twv

#print axioms Rank41.Twv.Band.action_eq
#print axioms Rank41.Twv.Band.action_ok
