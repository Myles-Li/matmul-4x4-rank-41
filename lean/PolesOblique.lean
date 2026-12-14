import PolesSpan

/-! # The kernel lines span the source -/

noncomputable section
namespace Rank41.Poles
open Module Motion Extn Filter


variable {X Y : Type} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    [AddCommGroup Y] [Module ℂ Y] [FiniteDimensional ℂ Y]

theorem quotient_pencil {A B : X →ₗ[ℂ] Y} {U : Submodule ℂ X} {D : Submodule ℂ Y}
    (large : finrank ℂ Y < finrank ℂ X)
    (size : finrank ℂ D + 1 = finrank ℂ U)
    (b : U.map B = D) (k : LinearMap.ker B ≤ U)
    (t : ∀ c : ℂ, U.map (A + c • B) = D)
    (g : ∀ c : ℂ, LinearMap.ker (A + c • B) ≤ U) :
    U = ⊤ := by
  by_contra bad
  have q (L : X →ₗ[ℂ] Y) (l : U.map L = D) : U ≤ LinearMap.ker (D.mkQ.comp L) :=
    fun x hx => (Submodule.Quotient.mk_eq_zero _).mpr (l ▸ (show L x ∈ U.map L from ⟨x,hx,rfl⟩))
  have kill (L : X →ₗ[ℂ] Y) (l : U.map L = D) (sub : LinearMap.ker L ≤ U)
      (x : X) (e : D.mkQ (L x) = 0) : U.mkQ x = 0 := by
    have m := (Submodule.Quotient.mk_eq_zero _).mp e
    rw [← l] at m
    obtain ⟨y,hy,ey⟩ := m
    have z : x - y ∈ U := sub (LinearMap.mem_ker.mpr (by rw [map_sub,ey,sub_self]))
    exact (Submodule.Quotient.mk_eq_zero _).mpr ((U.sub_mem_iff_left hy).mp z)
  have a : U.map A = D := by simpa only [zero_smul,add_zero] using t 0
  let P := U.liftQ (D.mkQ.comp B) (q B b)
  let Q := U.liftQ (D.mkQ.comp A) (q A a)
  have du := U.finrank_quotient_add_finrank
  have dd := D.finrank_quotient_add_finrank
  have strict := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr bad)
  rw [finrank_top] at strict
  rcases singular_member P Q (by omega) (by omega) with ⟨x,nx,hx⟩|⟨c,x,nx,hx⟩
  · obtain ⟨w,rfl⟩ := U.mkQ_surjective x
    exact nx (kill B b k w hx)
  obtain ⟨w,rfl⟩ := U.mkQ_surjective x
  apply nx
  apply kill _ (t (-c)) (g (-c))
  change D.mkQ (A w) = c • D.mkQ (B w) at hx
  rw [LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul,hx,neg_smul,add_neg_cancel]

theorem kernel_span {A B : X →ₗ[ℂ] Y} {u : ℂ → X} {v : X} {d : ℕ}
    (large : finrank ℂ Y < finrank ℂ X)
    (r : Runs u d v) (nv : v ≠ 0) (bv : B v = 0)
    (nu : ∀ t, u t ≠ 0) (e : ∀ t, (A + t • B) (u t) = 0)
    (db : finrank ℂ (LinearMap.ker B) = 1)
    (dk : ∀ t : ℂ, finrank ℂ (LinearMap.ker (A + t • B)) = 1) :
    scores u = ⊤ := by
  let U := scores u
  let D := U.map B
  have k : LinearMap.ker B ≤ U := contained_kernel db (leading_mem r) bv nv
  have a (t) : u t ∈ U := Submodule.subset_span ⟨_,rfl⟩
  have g (t) : LinearMap.ker (A + t • B) ≤ U := contained_kernel (dk t) (a t) (e t) (nu t)
  have sd := same_image db k
  apply quotient_pencil large sd rfl k _ g
  intro c
  have sc := same_image (dk c) (g c)
  apply Submodule.eq_of_le_of_finrank_le _ (by omega)
  apply Submodule.map_le_iff_le_comap.mpr
  apply Submodule.span_le.mpr
  rintro _ ⟨t,rfl⟩
  have q : A (u t) + t • B (u t) = 0 := e t
  refine ⟨(c-t) • u t,U.smul_mem _ (a t),?_⟩
  rw [map_smul,LinearMap.add_apply,LinearMap.smul_apply,eq_neg_of_add_eq_zero_left q,sub_smul]
  abel

end Rank41.Poles

#print axioms Rank41.Poles.kernel_span

