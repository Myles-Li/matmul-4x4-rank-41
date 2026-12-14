import SevenDetect
import ExtnClosed

/-! # Perturbing the hyperplane of a net -/

noncomputable section
namespace Rank41.Seven
open Module Matrix Rank41.Incidence Rank41.Radial
open Pencil Restriction Twv

variable {C : Submodule ℂ (End ℂ V)} {y : V}

open Filter Topology

theorem bilinear_cont {A B D : Type} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [FiniteDimensional ℂ A] [NormedAddCommGroup B] [NormedSpace ℂ B]
    [FiniteDimensional ℂ B] [NormedAddCommGroup D] [NormedSpace ℂ D]
    (f : A →ₗ[ℂ] B →ₗ[ℂ] D) {Z : Type} [TopologicalSpace Z] {a : Z → A} {b : Z → B}
    (ca : Continuous a) (cb : Continuous b) : Continuous (fun x => f (a x) (b x)) := by
  let L : (B →ₗ[ℂ] D) →ₗ[ℂ] (B →L[ℂ] D) := LinearMap.toContinuousLinearMap.toLinearMap
  exact ((L.comp f).continuous_of_finiteDimensional.comp ca).clm_apply cb

theorem Net.near (g : Net C y) (v : V) :
    ∀ᶠ t in 𝓝 (0 : ℂ), Net C (step y v t) := by
  let A := Fin 7 → ℂ
  let : AddCommGroup C := Module.addCommMonoidToAddCommGroup ℂ
  let e : A ≃ₗ[ℂ] C := LinearEquiv.ofFinrankEq _ _ (by rw [g.dim];simp [A])
  let L := C.subtype.comp e.toLinearMap
  have eq (b : V) : LinearMap.range (L.flip b) = atPoint C b := by
    apply le_antisymm
    · rintro _ ⟨a,rfl⟩
      exact ⟨_,(e a).property,rfl⟩
    rintro _ ⟨T,h,rfl⟩
    obtain ⟨a,k⟩ := e.surjective ⟨T,h⟩
    exact ⟨a,LinearMap.congr_fun (show L a = T from congrArg Subtype.val k) b⟩
  let H (t : ℂ) (x : A) := L x (step y v t) = 0 ∧ rk (L x) ≤ 1
  have cl : IsClosed {u : ℂ × A | H u.1 u.2} :=
    (isClosed_eq (bilinear_cont L continuous_snd ((cont_step y v).comp continuous_fst))
      continuous_const).inter ((Extn.rank_closed L 1).preimage continuous_snd)
  have scale (t x) (c : ℂ) (h : H t x) : H t (c • x) := by
    unfold H
    rw [map_smul]
    refine ⟨by rw [LinearMap.smul_apply,h.1,smul_zero],le_trans (rk_mono ?_) h.2⟩
    intro z a
    rw [LinearMap.smul_apply,a,smul_zero]
  have zero (x) (h : H 0 x) : x = 0 := by
    by_contra n
    have d : L x ≠ 0 := fun a => n (e.injective ((Subtype.ext a).trans (map_zero _).symm))
    have j : L x y = 0 := by simpa using h.1
    exact (by decide : ¬ 2 ≤ 1) ((g.avoids _ (e x).property d j).trans h.2)
  have w : y ∈ {b | rk (L.flip b) ≤ 3}ᶜ := by
    change ¬ rk (L.flip y) ≤ 3
    rw [rk,eq,g.full,finrank_top,dimV]
    decide
  have u := (cont_step y v).continuousAt (x := 0)
  filter_upwards [Extn.avoid_near H cl scale zero,
    u (((Extn.rank_closed L.flip 3).isOpen_compl).mem_nhds (by rw [step_zero];exact w)),
    u.eventually_ne (by rw [step_zero];exact g.ny)] with t a b n
  refine ⟨n,g.dim,g.sym,?_,?_⟩
  · change ¬ rk (L.flip (step y v t)) ≤ 3 at b
    rw [← eq]
    apply Submodule.eq_of_le_of_finrank_le le_top
    rw [finrank_top,dimV]
    exact Nat.lt_of_not_ge b
  intro T h n' k
  obtain ⟨x,l⟩ := e.surjective ⟨T,h⟩
  have m : L x = T := congrArg Subtype.val l
  by_contra! q
  have j := a x (by unfold H;rw [m];exact ⟨k,Nat.le_of_lt_succ q⟩)
  exact n' (by rw [← m,j,map_zero])

end Rank41.Seven

#print axioms Rank41.Seven.Net.near
