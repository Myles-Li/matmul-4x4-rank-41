import BinaryMap

/-! # Strict growth for a pencil without singular members -/

noncomputable section
namespace Rank41.LinearPencil
open Module Matrix Rank41.Incidence

variable {X Y : Type} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    [AddCommGroup Y] [Module ℂ Y] [FiniteDimensional ℂ Y]

structure Free (f g : X →ₗ[ℂ] Y) : Prop where
  left : Function.Injective f
  right : Function.Injective g
  apart : ∀ t : ℂ, ∀ x : X, g x = t • f x → x = 0

variable {f g : X →ₗ[ℂ] Y}

theorem growth (p : Free f g) {U : Submodule ℂ X} {W : Submodule ℂ Y}
    (pos : 0 < finrank ℂ U) (a : ∀ x ∈ U, f x ∈ W) (b : ∀ x ∈ U, g x ∈ W) :
    finrank ℂ U < finrank ℂ W := by
  let F := (f.domRestrict U).codRestrict W (fun x => a _ x.property)
  let G := (g.domRestrict U).codRestrict W (fun x => b _ x.property)
  by_contra! small
  rcases singular_member F G pos small with ⟨x,n,e⟩ | ⟨t,x,n,e⟩
  · exact n (Subtype.ext (p.left ((congrArg Subtype.val e).trans (map_zero f).symm)))
  · exact n (Subtype.ext (p.apart t _ (congrArg Subtype.val e)))

theorem cancel_step (p : Free f g) (size : finrank ℂ Y ≤ finrank ℂ X + 1)
    (M : Y →ₗ[ℂ] X) (same : ∀ x, f (M (g x)) = g (M (f x))) :
    LinearMap.range (M.comp f) = LinearMap.range M ∧
    LinearMap.range (M.comp g) = LinearMap.range M := by
  let U := LinearMap.ker (M.comp f)
  have s (x : X) : M (f x) = 0 ↔ M (g x) = 0 := by
    constructor
    · intro e
      apply p.left
      rw [same,e,map_zero,map_zero]
    intro e
    apply p.right
    rw [← same,e,map_zero,map_zero]
  have ss (x) (h : x ∈ U) : g x ∈ LinearMap.ker M := (s x).mp h
  have eq : LinearMap.ker (M.comp g) = U := Submodule.ext fun x => (s x).symm
  have upper : finrank ℂ (LinearMap.range M) + finrank ℂ U ≤ finrank ℂ X := by
    by_cases a : 0 < finrank ℂ U
    · have z := growth p a (fun x h => (show M (f x) = 0 from h)) ss
      have k := M.finrank_range_add_finrank_ker
      omega
    have e := Submodule.finrank_le (LinearMap.range M)
    omega
  have x := (M.comp f).finrank_range_add_finrank_ker
  have y := (M.comp g).finrank_range_add_finrank_ker
  rw [eq] at y
  change _ + finrank ℂ U = _ at x
  exact ⟨Submodule.eq_of_le_of_finrank_le (LinearMap.range_comp_le_range f M) (by omega),
    Submodule.eq_of_le_of_finrank_le (LinearMap.range_comp_le_range g M) (by omega)⟩

theorem cancel (p : Free f g) (size : finrank ℂ Y ≤ finrank ℂ X + 1)
    (M : Y →ₗ[ℂ] X) (same : ∀ x, f (M (g x)) = g (M (f x))) : M = 0 := by
  obtain ⟨a,_⟩ := cancel_step p size M same
  have up : finrank ℂ (LinearMap.range (f.domRestrict (LinearMap.range M))) ≤
      finrank ℂ (LinearMap.range M) := LinearMap.finrank_range_le _
  by_contra n
  have pos : 0 < finrank ℂ (LinearMap.range M) := by
    apply Nat.pos_of_ne_zero
    exact fun e => n (LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp e))
  apply Nat.not_lt.mpr up
  apply growth p pos
  · exact fun x h => ⟨⟨x,h⟩,rfl⟩
  intro x hx
  obtain ⟨y,rfl⟩ := a.ge hx
  exact ⟨⟨_,show M (g y) ∈ LinearMap.range M from ⟨_,rfl⟩⟩,same y⟩

end Rank41.LinearPencil

#print axioms Rank41.LinearPencil.growth
#print axioms Rank41.LinearPencil.cancel
