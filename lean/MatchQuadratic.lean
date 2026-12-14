import BinaryMap

/-! # A quadratic relation on two matched injections -/

noncomputable section
namespace Rank41.Motion
open Module Matrix Rank41.Incidence

open Filter


abbrev T := V × ℂ × ℂ
abbrev head : T →ₗ[ℂ] V := LinearMap.fst ℂ V (ℂ × ℂ)
abbrev tail : T →ₗ[ℂ] ℂ × ℂ := LinearMap.snd ℂ V (ℂ × ℂ)
abbrev coord (i : Fin 4) : T →ₗ[ℂ] ℂ := (LinearMap.proj i).comp head

theorem dimT : finrank ℂ T = 6 := by simp [T,V,V4,finrank_prod]

variable {X Y : Type} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    [AddCommGroup Y] [Module ℂ Y]

omit [FiniteDimensional ℂ X] in
theorem reverse_ne {x y : X} (nx : x ≠ 0) (h : ∀ c : ℂ, y ≠ c • x) (c : ℂ) :
    x ≠ c • y := by
  intro e
  by_cases n : c = 0
  · rw [n,zero_smul] at e
    exact nx e
  exact h c⁻¹ (by rw [e,inv_smul_smul₀ n])

theorem linear_vanish (d : 2 ≤ finrank ℂ X) (P Q : X →ₗ[ℂ] Y)
    (ne : ∀ x, x ≠ 0 → ∀ c : ℂ, Q x ≠ c • P x)
    (l : Y →ₗ[ℂ] ℂ)
    (symm : ∀ x y, l (P x) • Q y + l (Q y) • P x = l (P y) • Q x + l (Q x) • P y)
    (x : X) : l (P x) = 0 := by
  by_contra n
  have k : LinearMap.ker (l.comp P) ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by rw [finrank_self]; exact d)
  obtain ⟨y,hy,ny⟩ := Submodule.exists_mem_ne_zero_of_ne_bot k
  have eq := symm x y
  rw [show l (P y) = 0 from hy,zero_smul,zero_add] at eq
  have t := congrArg l eq
  rw [map_add,map_smul,map_smul,map_smul,smul_eq_mul,smul_eq_mul,smul_eq_mul,
    show l (P y) = 0 from hy,mul_zero,mul_comm (l (Q y)),← two_mul] at t
  have z := (mul_eq_zero.mp ((mul_eq_zero.mp t).resolve_left two_ne_zero)).resolve_left n
  rw [z,zero_smul,add_zero] at eq
  exact ne y ny ((l (P x))⁻¹ * l (Q x))
    (by rw [← smul_smul,← eq,inv_smul_smul₀ n])

theorem quadratic (d : 2 ≤ finrank ℂ X) (P Q : X →ₗ[ℂ] T)
    (ip : Function.Injective P)
    (ne : ∀ x, x ≠ 0 → ∀ c : ℂ, Q x ≠ c • P x)
    (symm : ∀ (i : Fin 4) x y, coord i (P x) • Q y + coord i (Q y) • P x =
        coord i (P y) • Q x + coord i (Q x) • P y) : False := by
  have p (x) : (P x).1 = 0 := funext fun i => linear_vanish d P Q ne (coord i) (symm i) x
  have rev (x : X) (nx : x ≠ 0) : ∀ c : ℂ, P x ≠ c • Q x :=
    reverse_ne (fun e => nx (ip (e.trans (map_zero _).symm))) (ne x nx)
  have q (x) : (Q x).1 = 0 := by
    funext i
    exact linear_vanish d Q P rev (coord i)
      (fun a b => by rw [add_comm,(symm i b a),add_comm]) x
  have dup {x y} (e : (P x).2 = (P y).2) : x = y :=
    ip (Prod.ext ((p x).trans (p y).symm) e)
  have t := singular_member (tail.comp P) (tail.comp Q) (by omega)
    (by simpa [finrank_prod] using d)
  rcases t with ⟨x,nx,hx⟩ | ⟨c,x,nx,hx⟩
  · exact nx (dup (by rw [map_zero]; exact hx))
  · exact ne x nx c (Prod.ext (by simp [q,p]) hx)

def CrossLaw (f g : T →ₗ[ℂ] Y) : Prop :=
  ∀ p q u v, f p = g q → f u = g v → ∀ i, coord i p • v + coord i v • p =
    coord i u • q + coord i q • u

theorem matched (f g : T →ₗ[ℂ] Y) (ig : Function.Injective g)
    (ne : ∀ c : ℂ, Function.Injective (f - c • g)) (law : CrossLaw f g) :
    11 ≤ finrank ℂ (LinearMap.range f ⊔ LinearMap.range g : Submodule ℂ Y) := by
  let L := f.coprod (-g)
  let K := LinearMap.ker L
  by_contra! small
  have sub : LinearMap.range L ≤ LinearMap.range f ⊔ LinearMap.range g := by
    rintro _ ⟨⟨p,q⟩,rfl⟩
    exact Submodule.add_mem_sup ⟨p,rfl⟩ ⟨-q,map_neg _ _⟩
  have d : 2 ≤ finrank ℂ K := by
    have a := (Submodule.finrank_mono sub).trans_lt small
    have h := L.finrank_range_add_finrank_ker
    rw [finrank_prod,dimT] at h
    unfold K
    omega
  let P := (LinearMap.fst ℂ T T).domRestrict K
  let Q := (LinearMap.snd ℂ T T).domRestrict K
  have eq (x : K) : f (P x) = g (Q x) :=
    sub_eq_zero.mp (by rw [sub_eq_add_neg]; exact x.property)
  have ip : Function.Injective P := by
    intro x y h
    have v := (eq x).symm.trans ((congrArg f h).trans (eq y))
    exact Subtype.ext (Prod.ext h (ig v))
  apply quadratic d P Q ip _ (fun i x y => law _ _ _ _ (eq x) (eq y) i)
  intro x nx c e
  apply nx
  apply ip
  apply ne c
  have a := eq x
  rw [e,map_smul] at a
  rw [map_zero,map_zero]
  exact sub_eq_zero.mpr a

end Rank41.Motion

#print axioms Rank41.Motion.quadratic
