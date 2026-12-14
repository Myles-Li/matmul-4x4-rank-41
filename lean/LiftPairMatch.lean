import SweepTwelve

/-! # The first projection of the space of matched pairs -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r} {d : Chart t} (m : Model d)


namespace Chart

theorem second_iff {T U : Tensor 40} :
    (T,U) ∈ d.secondMatch ↔ T ∈ t.pool ∧ U ∈ t.pool ∧
      ∀ a, signal 40 d.f (T a) + signal 40 d.j (U a) = 0 := by
  rw [secondMatch,match_iff]
  constructor
  · exact fun h => ⟨h.1.1,h.1.2,fun a => (h.2 a).2⟩
  rintro ⟨h,k,l⟩
  exact ⟨⟨h,k⟩,fun a => ⟨⟨((t.pool_iff _).mp h).2 a,((t.pool_iff _).mp k).2 a⟩,l a⟩⟩

theorem vertical {U : Tensor 40} (p : U ∈ cut t d.j) : (0,U) ∈ d.secondMatch := by
  apply d.second_iff.mpr
  exact ⟨t.pool.zero_mem,p.1,fun a => by
    rw [LinearMap.zero_apply,map_zero,zero_add];exact (cut_at p a).2⟩

theorem first_surj (z : finrank ℂ (cut t d.j) ≤ 1) {T : Tensor 40} (h : T ∈ t.pool) :
    ∃ U, (T,U) ∈ d.secondMatch := by
  let _ := tensor_finite (n := 40)
  let _ := Module.addCommMonoidToAddCommGroup ℂ (M := Tensor 40)
  let P := LinearMap.fst ℂ (Tensor 40) (Tensor 40)
  let J := (0 : Tensor 40 →ₗ[ℂ] Tensor 40).prod LinearMap.id
  have k : d.secondMatch ⊓ LinearMap.ker P ≤ (cut t d.j).map J := by
    rintro ⟨A,B⟩ ⟨a,b⟩
    change A = 0 at b
    subst A
    obtain ⟨_,p,q⟩ := d.second_iff.mp a
    refine ⟨B,⟨p,LinearMap.mem_ker.mpr (LinearMap.ext fun c => ?_)⟩,rfl⟩
    have v := q c
    rw [LinearMap.zero_apply,map_zero,zero_add] at v
    exact v
  have l : d.secondMatch.map P = t.pool := by
    apply Submodule.eq_of_le_of_finrank_le
    · rintro _ ⟨⟨A,B⟩,p,rfl⟩
      exact (d.second_iff.mp p).1
    have q := balance d.secondMatch P
    rw [d.third_exact.1] at q
    have a := (Submodule.finrank_mono k).trans ((Submodule.finrank_map_le _ _).trans z)
    rw [d.size]
    omega
  obtain ⟨⟨A,B⟩,p,u⟩ := l.ge h
  exact ⟨B,by rw [← show A = T from u];exact p⟩

end Chart

end Rank41.Ten

#print axioms Rank41.Ten.Chart.first_surj
#print axioms Rank41.Ten.Chart.vertical
