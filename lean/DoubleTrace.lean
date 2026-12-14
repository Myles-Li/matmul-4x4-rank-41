import DoubleLower

/-! # Matching passes down through all contractions -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r}


variable {n : ℕ}

def Agree (f g : FormsDual n) :=
  ∀ x y : binary n, x.val.1 = y.val.2 → x.val.2 = 0 → y.val.1 = 0 → f x + g y = 0

theorem Agree.downward {f g : FormsDual (n+1)} (h : Agree f g) (a : V) :
    Agree (down n f a) (down n g a) := by
  intro x y p q k
  rw [down_at,down_at]
  apply h
  · change x.val.1 * letter a = y.val.2 * letter a
    rw [p]
  · change x.val.2 * letter a = 0
    rw [q,zero_mul]
  change y.val.1 * letter a = 0
  rw [k,zero_mul]

def partLeft : Module.Dual ℂ Triple →ₗ[ℂ] FormsDual 5 :=
  (pack.comp (LinearMap.inl ℂ _ _)).dualMap

def partRight : Module.Dual ℂ Triple →ₗ[ℂ] FormsDual 5 :=
  (pack.comp (LinearMap.inr ℂ _ _)).dualMap

theorem part_sum (u : Module.Dual ℂ Triple) (x y : binary 5) :
    partLeft u x + partRight u y = u (pack (x,y)) := by
  change u (pack (x,0)) + u (pack (0,y)) = _
  rw [← map_add,← map_add,Prod.mk_add_mk,add_zero,zero_add]

theorem part_agree (u : Module.Dual ℂ Triple) : Agree (partLeft u) (partRight u) := by
  intro x y p q k
  rw [part_sum]
  have z : pack (x,y) = 0 :=
    Prod.ext (Subtype.ext (Prod.ext (sub_eq_zero.mpr p) q)) (Subtype.ext k)
  rw [z,map_zero]

theorem parts_zero {u : Module.Dual ℂ Triple} (p : partLeft u = 0)
    (q : partRight u = 0) : u = 0 := by
  apply LinearMap.ext
  intro a
  obtain ⟨⟨x,y⟩,rfl⟩ := pack_onto a
  rw [← part_sum,p,q,LinearMap.zero_apply,LinearMap.zero_apply,add_zero];rfl

theorem parts_solution {e : Equations} {u : Module.Dual ℂ Triple} (h : u ∈ e.pairedSolutions) :
    partLeft u ∈ e.solutions 3 ∧ partRight u ∈ e.solutions 3 := by
  have z (x y : Equations.sources 3) :
      partLeft u (e.generators 3 x) + partRight u (e.generators 3 y) = 0 := by
    rw [part_sum]
    exact (Submodule.mem_dualAnnihilator _).mp h _ ⟨(x,y),rfl⟩
  rw [e.sol_iff,e.sol_iff]
  exact ⟨fun x => by simpa using z x 0,fun y => by simpa using z 0 y⟩

end Rank41.Ten

#print axioms Rank41.Ten.Agree.downward
#print axioms Rank41.Ten.parts_solution
