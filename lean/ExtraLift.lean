import ExtnChannels

/-! # Persistence of uniqueness for a line modulo a fixed target -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter


variable {X Y : Type} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    [AddCommGroup Y] [Module ℂ Y] [FiniteDimensional ℂ Y]

abbrev Lift (X Y : Type) [AddCommGroup Y] [Module ℂ Y] := X × (V →ₗ[ℂ] Y)

def evaluate (A : X →ₗ[ℂ] T →ₗ[ℂ] Y) (f : T →ₗ[ℂ] V) :
    Lift X Y →ₗ[ℂ] T →ₗ[ℂ] Y :=
  A.coprod (-(LinearMap.lcomp ℂ Y f))

theorem stable (A : X →ₗ[ℂ] T →ₗ[ℂ] Y) (f g : T →ₗ[ℂ] V)
    (onto : Function.Surjective f) {u : X} (nu : u ≠ 0) (z : A u = 0)
    (h : ∀ v, LinearMap.ker f ≤ LinearMap.ker (A v) → v ∈ line u) :
    ∀ᶠ t : ℂ in cofinite, ∀ v, LinearMap.ker (f - t • g) ≤ LinearMap.ker (A v) →
      v ∈ line u := by
  let R := LinearMap.ker (evaluate A f)
  let U := line (u,(0 : V →ₗ[ℂ] Y))
  have low : finrank ℂ R ≤ 1 := by
    apply le_trans _ (line_le (u,(0 : V →ₗ[ℂ] Y)))
    apply Submodule.finrank_mono
    rintro ⟨v,P⟩ m
    have e : A v = P.comp f := sub_eq_zero.mp (by rw [sub_eq_add_neg]; exact m)
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp (h v (by
      intro x hx
      rw [e,LinearMap.mem_ker,LinearMap.comp_apply,LinearMap.mem_ker.mp hx,map_zero]))
    rw [map_smul,z,smul_zero] at e
    have p : P = 0 := LinearMap.ext (fun x => by
      obtain ⟨y,rfl⟩ := onto x
      exact LinearMap.congr_fun e.symm y)
    exact Submodule.mem_span_singleton.mpr ⟨c,Prod.ext rfl (by simp [p])⟩
  let J : Lift X Y →ₗ[ℂ] T →ₗ[ℂ] Y :=
    evaluate (0 : X →ₗ[ℂ] T →ₗ[ℂ] Y) g
  have eq (t : ℂ) : evaluate A f - t • J = evaluate A (f - t • g) := by
    apply LinearMap.ext
    rintro ⟨v,P⟩
    apply LinearMap.ext
    intro x
    change A v x + -P (f x) - t • ((0:Y) + -P (g x)) =
      A v x + -P (f x - t • g x)
    rw [map_sub,map_smul,zero_add,smul_neg]
    abel
  have pos : 1 ≤ finrank ℂ U := (finrank_span_singleton
    (show (u,(0 : V →ₗ[ℂ] Y)) ≠ 0 from fun e => nu (congrArg Prod.fst e))).ge
  filter_upwards [ker_shrink (evaluate A f) J] with t ht v hv
  rw [eq] at ht
  let H := LinearMap.ker (evaluate A (f - t • g))
  have inc : U ≤ H := by
    apply (Submodule.span_singleton_le_iff_mem _ _).mpr
    change A u + -(0 : V →ₗ[ℂ] Y).comp (f-t • g) = 0
    simp [z]
  have equal : U = H := Submodule.eq_of_le_of_finrank_le inc ((ht.trans low).trans pos)
  obtain ⟨P,hP⟩ := factor_ker (f - t • g) (A v) (fun x hx => hv hx)
  have m : (v,P) ∈ H := by
    change A v + -P.comp (f-t • g) = 0
    rw [← sub_eq_add_neg]
    exact sub_eq_zero.mpr (LinearMap.ext hP)
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (equal.ge m)
  exact Submodule.mem_span_singleton.mpr ⟨c,congrArg Prod.fst hc⟩

end Rank41.Extra

#print axioms Rank41.Extra.stable
