import OuterCancel

/-! # Extra rank from two and three tangent directions -/

noncomputable section
namespace Rank41.Restriction
open Module Matrix Rank41.Incidence

open CoefficientRankSum RectangularCompletion

open Filter Motion


variable {ι : Type} [Fintype ι] {G : Square ℂ ι} {D : Submodule ℂ V}
    {T : Submodule ℂ Mat4} {x y : V}

theorem away {U : Submodule ℂ V} {b : V} (d : 2 ≤ finrank ℂ U) (n : b ≠ 0) :
    ∃ t ∈ U, t ∉ Submodule.span ℂ {b} := by
  by_contra! e
  have l : U ≤ Submodule.span ℂ {b} := fun t ht => e t ht
  have u := Submodule.finrank_mono l
  rw [finrank_span_singleton n] at u
  omega

theorem off_dim (U : Submodule ℂ V) (r : V) (nr : r ≠ 0) :
    finrank ℂ U ≤ finrank ℂ (U ⊓ perp r : Submodule ℂ V) + 1 := by
  have a := Submodule.finrank_sup_add_finrank_inf_eq U (perp r)
  have b := Submodule.finrank_le (U ⊔ perp r : Submodule ℂ V)
  have c : finrank ℂ (perp r) = 3 := perp_dim nr
  rw [dimV] at b
  exact (show ∀ u j l m : ℕ, l + j = u + m → l ≤ 4 → m = 3 → u ≤ j + 1 by intros; omega) _ _ _ _ a b c

theorem erase {r b t u v m : V} (hr : y ⬝ᵥ r = 1) (hb : b ∈ perp r) (ht : t ∈ perp r)
    (e : vecMulVec u b + vecMulVec v t = vecMulVec m y) :
    vecMulVec u b + vecMulVec v t = 0 := by
  have h := congrArg (fun A => A *ᵥ r) e
  rw [add_mulVec,outer_apply,outer_apply,outer_apply,dotProduct_comm b r,
    dotProduct_comm t r,show r ⬝ᵥ b = 0 from hb,show r ⬝ᵥ t = 0 from ht,
    hr,one_smul,zero_smul,zero_smul,add_zero] at h
  rw [e,← h,zero_vecMulVec]

theorem Point.tests (p : Point G D T x y) (c : CorrectOn G T) (d : 2 ≤ finrank ℂ D)
    (h : 2 ≤ finrank ℂ (fiber T x)) :
    2 ≤ rk (obstacle G x y) ∧ (3 ≤ finrank ℂ (fiber T x) → 4 ≤ rk (obstacle G x y)) := by
  obtain ⟨z,hz,nz⟩ := away d p.nx
  obtain ⟨_,e,s⟩ := Pencil.tests p.nx nz
  obtain ⟨j,ok,k⟩ := p.lift z hz
  have f : Fits G x y e (vecMulVec z y - vecMulVec x j) :=
    fun u => ⟨u,cross_pulse c ok s.ae s.ne u⟩
  obtain ⟨r,hr⟩ := normalized_dot p.ny
  let U := fiber T x ⊓ perp r
  have l := off_dim (fiber T x) r (fun m => by rw [m,dotProduct_zero] at hr; exact zero_ne_one hr)
  have pos : 0 < finrank ℂ U := (show ∀ a b : ℕ, 2 ≤ a → a ≤ b+1 → 0 < b by intros; omega) _ _ h l
  obtain ⟨b,hb,nb⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show U ≠ ⊥ from fun e => pos.ne (Submodule.finrank_eq_zero.mpr e).symm)
  let A := p.signal c (p.pure c s.ae hb.1)
  let R := p.signal c f
  constructor
  · apply two_test A R
    intro u hu hR
    obtain ⟨m,hm⟩ := p.equation c ok k s.ae s.ne hb.1 hb.1 (u := u) (v := 0) (w := 0)
      f (by rw [map_zero,add_zero]; exact hu) (by rw [map_zero]; exact hR)
        (by rw [map_zero,map_zero,add_zero])
    have q := erase hr hb.2 hb.2 hm
    rw [zero_vecMulVec,add_zero,vecMulVec_eq_zero] at q
    exact q.resolve_right nb
  intro hg
  obtain ⟨t,ht,nt⟩ := away (U := U) (by exact (show ∀ a b : ℕ, 3 ≤ a → a ≤ b+1 → 2 ≤ b by intros; omega) _ _ hg l) nb
  obtain ⟨u₁,u₂,rp⟩ := Pencil.tests nb nt
  apply three_test A (p.signal c (p.pure c s.ae ht.1)) R
  intro u v w h1 h2 h3
  obtain ⟨m,hm⟩ := p.equation c ok k s.ae s.ne hb.1 ht.1 f h1 h2 h3
  have q := erase hr hb.2 ht.2 hm
  have z₁ := congrArg (fun A => A *ᵥ u₁) q
  have z₂ := congrArg (fun A => A *ᵥ u₂) q
  rw [add_mulVec,outer_apply,outer_apply,dotProduct_comm b u₁,dotProduct_comm t u₁,
    rp.ad,rp.nd,one_smul,zero_smul,add_zero,zero_mulVec] at z₁
  rw [add_mulVec,outer_apply,outer_apply,dotProduct_comm b u₂,dotProduct_comm t u₂,
    rp.ae,rp.ne,one_smul,zero_smul,zero_add,zero_mulVec] at z₂
  exact ⟨z₁,z₂⟩

end Rank41.Restriction

#print axioms Rank41.Restriction.Point.tests
