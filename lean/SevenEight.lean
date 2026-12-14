import SevenAll
import SevenCenter

/-! # The eight-dimensional space of cubics and its unique quartic extension -/

noncomputable section
namespace Rank41.Seven
open Module Matrix Rank41.Incidence Rank41.Radial
open Pencil Restriction Twv

variable {C : Submodule ℂ (End ℂ V)} {y : V}

theorem Net.at_least (g : Net C y) : 8 ≤ finrank ℂ (admissible C) := by
  let : AddCommGroup C := Module.addCommMonoidToAddCommGroup ℂ
  let : AddCommGroup (reciprocal C) := Module.addCommMonoidToAddCommGroup ℂ
  have d := (LinearMap.pi (condition C)).finrank_range_add_finrank_ker
  have l := Submodule.finrank_le (LinearMap.range (LinearMap.pi (condition C)))
  rw [finrank_pi,twenty] at l
  exact (show ∀ a b c : ℕ, a+b=c → a ≤ 20 → 28 ≤ c → 8 ≤ b by intros;omega) _ _ _ d l g.lower

theorem Net.at_most (g : Net C y) : finrank ℂ (cubic C) ≤ 8 := by
  have d := balance (cubic C) (LinearMap.applyₗ y)
  have le : atPoint (cubic C) y ≤ C := by
    rintro _ ⟨f,m,rfl⟩
    exact m.1 _
  exact (show ∀ a b c : ℕ, a+b=c → a ≤ 7 → b ≤ 1 → c ≤ 8 by intros;omega)
    _ _ _ d ((Submodule.finrank_mono le).trans g.dim.le) (center_dim g)

theorem zero_fourth (g : Net C y) {Q : reciprocal C} (h : Q ∈ admissible C)
    (m : fourth C Q y = 0) : Q = 0 := by
  have w (a : V) : fourth C Q a ∈ center C y :=
    ⟨fourth_cubic g h a,show fourth C Q a y = 0 by rw [fourth_swap g,m];rfl⟩
  apply fourth_inj C
  rw [map_zero]
  apply LinearMap.ext
  intro a
  change fourth C Q a = 0
  by_contra n
  have l : LinearMap.range (fourth C Q a) ≤ atPoint (center C y) a := by
    rintro _ ⟨b,rfl⟩
    exact ⟨_,w b,fourth_swap g Q b a⟩
  have b := balance (center C y) (LinearMap.applyₗ a)
  exact (by decide : ¬ 3 ≤ 1) ((pencil_rank g (w a) n).trans ((Submodule.finrank_mono l).trans
    ((Nat.le.intro b).trans (center_dim g))))

def toThird (g : Net C y) : admissible C →ₗ[ℂ] cubic C :=
  (((LinearMap.applyₗ y).comp (fourth C)).domRestrict (admissible C)).codRestrict _
    (fun Q => fourth_cubic g Q.property y)

theorem Net.eight (g : Net C y) :
    finrank ℂ (cubic C) = 8 ∧ Function.Bijective (toThird g) := by
  let : AddCommGroup C := Module.addCommMonoidToAddCommGroup ℂ
  let : AddCommGroup (reciprocal C) := Module.addCommMonoidToAddCommGroup ℂ
  let : AddCommGroup (admissible C) := Module.addCommMonoidToAddCommGroup ℂ
  let : AddCommGroup (cubic C) := Module.addCommMonoidToAddCommGroup ℂ
  have h : Function.Injective (toThird g) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro Q e
    exact Subtype.ext (zero_fourth g Q.property (congrArg Subtype.val e))
  have le := LinearMap.finrank_le_finrank_of_injective h
  have a := g.at_least
  have b := g.at_most
  exact ⟨le_antisymm b (a.trans le),h,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (le_antisymm le (b.trans a))).mp h⟩

end Rank41.Seven

#print axioms Rank41.Seven.Net.eight
