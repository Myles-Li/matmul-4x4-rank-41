import TwvPulse
import PhysicalLift

/-! # Symmetric physical lifts with vanishing trace -/

noncomputable section
namespace Rank41.Twv
open Module Matrix Rank41.Incidence Rank41.Radial
variable {n : ℕ} {r : Radial n}


theorem physical_symm (f : V →ₗ[ℂ] V) (g : V → V) (p : Bil)
    (s : ∀ x a, p x a = p a x)
    (tr : ∀ x, (∑ i : Fin 4, probe (LinearMap.proj i) (p x (Pi.single i 1))) = 0)
    (eq : ∀ x a, vecMulVec x (f a) = vecMulVec a (g x) + p x a) :
    ∀ x a, f a = 0 ∧ p x a = 0 := by
  have w := swap_rows (fun t => f t.1 + g t.1) (by
    intro t u
    rw [vecMulVec_add,vecMulVec_add,eq,eq u.1,s]
    abel)
  have h (x : V) : g x = -f x := eq_neg_of_add_eq_zero_right (w (x,0,0))
  have r (x a : V) : p x a = vecMulVec a (f x) + vecMulVec x (f a) := by
    rw [eq x a,h,vecMulVec_neg]
    abel
  have z (a : V) : f a = 0 := by
    have k := tr a
    simp only [r] at k
    rw [← trace_sum f a,k,smul_zero]
  intro x a
  exact ⟨z a,by rw [r,z,z,vecMulVec_zero,vecMulVec_zero,zero_add]⟩

def physCandidate (r : Radial n) (s : Datum n) : V →ₗ[ℂ] Mat4 :=
  r.splitWord.comp ((diag r.F r.X).comp s.1)

theorem candidate_eq {s : Datum n} (l : Legal r.F r.i r.j s) (two : r.I.card = 2)
    (sm : finrank ℂ r.simult = 12) (z : pulse n r.y s = 0)
    (x : decodeRow r.F r.X s = 0) (p : decodeRow r.F r.P s = 0) (a : V) :
    vecMul r.y (physCandidate r s a) = 0 ∧
      send r.F r.X (physCandidate r s a) = diag r.F r.X (s.1 a) := by
  apply r.split_real
  rw [← full_kernel sm,Submodule.mem_inf,r.memS,LinearMap.mem_ker]
  have h := radial_pair l two z a
  rw [LinearMap.comp_apply,h.1,h.2,x,p,vecMulVec_zero]
  exact ⟨⟨rfl,off_diag _⟩,rfl⟩

theorem candidate_zero {s : Datum n} (l : Legal r.F r.i r.j s) (two : r.I.card = 2)
    (z : pulse n r.y s = 0)
    (d : ∀ a, vecMul r.y (physCandidate r s a) = 0 ∧
      send r.F r.X (physCandidate r s a) = diag r.F r.X (s.1 a)) (c x a : V) :
    vecMul c (physCandidate r s a) = 0 ∧ s.2 a (vecMulVec x c) = 0 := by
  let f := (atRow c).comp (physCandidate r s)
  let g := fun x => decodeRow r.F (r.surface c x) s
  refine physical_symm f g (pulse n c s) (l.2.1 c) (l.2.2.1 c) ?_ x a
  intro u v
  have m : OpenSlot r.F r.i r.j (r.surface c u) := ⟨r.adjust_A _,r.adjust_N _⟩
  have h := r.decode_x (r.surface c u) (r.covers two _ m.1 m.2) (physCandidate r s v)
  rw [(d v).2,raw_revert m two,l.2.2.2 _ m,r.surface_mul _ _ _ (d v).1] at h
  have e : s.2 v (r.surface c u) = s.2 v (vecMulVec u c) := by
    rw [r.surface_apply,r.adjust_eq,map_sub,map_sub,map_smul,map_smul,
      pulse_zero z,pulse_zero z,smul_zero,smul_zero,sub_zero,sub_zero]
  rw [e] at h
  exact h.symm

end Rank41.Twv

#print axioms Rank41.Twv.candidate_zero
