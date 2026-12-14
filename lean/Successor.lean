import DoubleBound
import PairGrid

/-! # Controlling three successive output errors -/

noncomputable section
namespace Rank41.Radial
open Module Matrix Rank41.Incidence
variable {n : ℕ} (r : Radial n)


open Pencil

theorem balance {X : Type} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    (f g : X →ₗ[ℂ] Mat4) :
    rk g + rk (f.domRestrict (LinearMap.ker g)) =
      rk f + rk (g.domRestrict (LinearMap.ker f)) := by
  have h (a b : X →ₗ[ℂ] Mat4) :
      rk (a.domRestrict (LinearMap.ker b)) +
        finrank ℂ (LinearMap.ker a ⊓ LinearMap.ker b : Submodule ℂ X) =
          finrank ℂ (LinearMap.ker b) := by
    have e : (LinearMap.ker (a.domRestrict (LinearMap.ker b))).map (LinearMap.ker b).subtype =
        LinearMap.ker a ⊓ LinearMap.ker b := by
      ext u
      constructor
      · rintro ⟨v,hv,rfl⟩; exact ⟨hv,v.property⟩
      · rintro ⟨ha,hb⟩; exact ⟨⟨_,hb⟩,ha,rfl⟩
    rw [← e,Submodule.finrank_map_subtype_eq]
    exact LinearMap.finrank_range_add_finrank_ker _
  have a := h f g
  have b := h g f
  rw [inf_comm] at b
  have m := f.finrank_range_add_finrank_ker
  have u := g.finrank_range_add_finrank_ker
  unfold rk at *
  omega

abbrev passWords (D : Submodule ℂ Mat4) :=
  supportedOff r.I ⊓ D.comap (out r.F)

def advance (D : Submodule ℂ Mat4) :=
  LinearMap.range ((r.decode r.P).domRestrict (r.passWords D))

theorem advance_mem {D : Submodule ℂ Mat4} {w : Word ℂ (Fin n)}
    (off : ∀ k ∈ r.I, w k = 0) (a : out r.F w ∈ D) :
    r.decode r.P w ∈ r.advance D :=
  ⟨⟨w,(off_iff _ _).mpr off,a⟩,rfl⟩

theorem advance_has (D : Submodule ℂ Mat4) : r.J ≤ r.advance D := by
  intro M h
  obtain ⟨w,hw,rfl⟩ := (r.J_mem _).mp h
  obtain ⟨e,f⟩ := (r.memS w).mp hw
  exact r.advance_mem f (by rw [e]; exact D.zero_mem)

theorem advance_mono {D D' : Submodule ℂ Mat4} (l : D ≤ D') :
    r.advance D ≤ r.advance D' := by
  rintro _ ⟨w,rfl⟩
  exact r.advance_mem ((off_iff _ _).mp w.property.1) (l w.property.2)

theorem edge_zero (g : r.Covered) (a : r.E) :
    ∃ w : Word ℂ (Fin n), (∀ k ∈ r.I, w k = 0) ∧
      out r.F w = r.edge a ∧ r.decode r.P w = 0 := by
  obtain ⟨w,o,h,q⟩ := a.property r.p (Or.inr g)
  let B := vecMulVec r.v a.val.2
  have yb : vecMul r.y B = a.val.2 := by rw [show B = _ from rfl,vecMul_vecMulVec,r.yv,one_smul]
  refine ⟨w - send r.F r.X B,fun i hi => by simp [o i hi,r.silent i hi],?_,?_⟩
  · rw [map_sub,h,recover _ r.correct,vecMulVec_mul,yb]
    rfl
  · rw [map_sub,q,r.decode_x _ (r.g.pure_respects r.pure),vecMulVec_mul,yb,sub_self]

theorem advance_dim (g : r.Covered) {D : Submodule ℂ Mat4} (s : r.J ≤ D) :
    finrank ℂ (r.advance D) + finrank ℂ r.E ≤ finrank ℂ D + finrank ℂ r.J := by
  let f := (out r.F).domRestrict (r.passWords D)
  let q := (r.decode r.P).domRestrict (r.passWords D)
  have a : LinearMap.range f ≤ D := by rintro _ ⟨w,rfl⟩; exact w.property.2
  have b : LinearMap.range (q.domRestrict (LinearMap.ker f)) ≤ r.J := by
    rintro _ ⟨w,rfl⟩
    exact (r.J_mem _).mpr ⟨w.val.val,(r.memS _).mpr
      ⟨w.property,(off_iff _ _).mp w.val.property.1⟩,rfl⟩
  have u : LinearMap.range r.edge ≤ LinearMap.range (f.domRestrict (LinearMap.ker q)) := by
    rintro _ ⟨z,rfl⟩
    obtain ⟨w,o,h,k⟩ := r.edge_zero g z
    have hw : out r.F w ∈ D := by rw [h]; exact s (r.from_E z.property)
    exact ⟨⟨⟨w,(off_iff _ _).mpr o,hw⟩,k⟩,h⟩
  have v := Submodule.finrank_mono u
  rw [LinearMap.finrank_range_of_inj r.edge_inj] at v
  exact (Nat.add_le_add_left v _).trans
    ((balance f q).le.trans (Nat.add_le_add (Submodule.finrank_mono a) (Submodule.finrank_mono b)))

abbrev errors := r.advance (r.advance r.J)

theorem err_dim (g : r.Covered) :
    finrank ℂ r.errors + 2 * finrank ℂ r.E ≤ 3 * finrank ℂ r.J := by
  have a := r.advance_dim g (D := r.J) le_rfl
  have b := r.advance_dim g (r.advance_has r.J)
  exact (show ∀ i j k e : ℕ, j + e ≤ i + i → k + e ≤ j + i → k + 2*e ≤ 3*i by
    intros; omega) _ _ _ _ a b

end Rank41.Radial

#print axioms Rank41.Radial.balance
#print axioms Rank41.Radial.err_dim
