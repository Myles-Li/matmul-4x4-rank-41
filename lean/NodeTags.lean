import FixedRows

/-! # The binary equations satisfied by each pair of normalized inputs -/

noncomputable section
namespace Rank41.Radial.Six
open Module Matrix Rank41.Incidence

open Pencil Restriction
variable {n : ℕ} {r s : Radial n} {a : Fin 6 → V} (p : r.Six a)

include p


omit p in
def Fits (x y : ℂ) : Option ℂ → Prop
  | none => x = 0
  | some b => y = b * x

omit p in
theorem fits_three {u v w : Option ℂ} {x y : ℂ} (a : Fits x y u) (b : Fits x y v)
    (e : u = v → u = w) : Fits x y w := by
  by_cases t : u = v
  · rw [← e t]; exact a
  have z : x = 0 ∧ y = 0 := by
    cases u <;> cases v <;> simp only [Fits] at a b <;> try contradiction
    · exact ⟨a,by rw [b,a,mul_zero]⟩
    · exact ⟨b,by rw [a,b,mul_zero]⟩
    have f : x = 0 := by_contradiction fun n => t (congrArg some (mul_right_cancel₀ n (a.symm.trans b)))
    exact ⟨f,by rw [a,f,mul_zero]⟩
  cases w <;> simp [Fits,z.1,z.2]

open scoped Classical
def tag (i : Fin n) : Option ℂ :=
  if r.ratio i = p.t 4 then none
  else some (p.factor * (r.ratio i - p.t 5) / (r.ratio i - p.t 4))

theorem fits_iff (x y : ℂ) (i : Fin n) :
    Fits x y (p.tag i) ↔ (r.ratio i - p.t 4) * y = p.factor * (r.ratio i - p.t 5) * x := by
  unfold tag
  split_ifs with e
  · rw [e,sub_self,zero_mul,eq_comm (a := (0 : ℂ)),mul_eq_zero]
    simp [Fits,p.factor_ne,p.apart (i := 4) (j := 5) (by decide)]
  change y = _ / _ * x ↔ _
  rw [div_mul_eq_mul_div,eq_div_iff (sub_ne_zero.mpr e),mul_comm y]

theorem tagged (B : r.pairSpace) (i : Fin n) (hi : i ∉ r.I) :
    Fits (r.F.right i (p.front B)) (r.F.right i (p.back B)) (p.tag i) := by
  have h := r.gap_active B hi rfl
  change r.F.right i (r.mate B - r.ratio i • B.val) = 0 at h
  rw [map_sub,map_smul,smul_eq_mul,sub_eq_zero] at h
  apply (p.fits_iff _ _ _).mpr
  unfold front back gapInput
  simp only [LinearMap.smul_apply,LinearMap.sub_apply,Submodule.subtype_apply,map_smul,
    map_sub,smul_eq_mul,h]
  ring

theorem vanishes (A B : Mat4)
    (h : ∀ i ∉ r.I, Fits (r.F.right i A) (r.F.right i B) (p.tag i)) : vecMul r.y A = 0 := by
  let D := B - p.factor • A
  let C := p.t 4 • B - (p.factor * p.t 5) • A
  have e : send r.F r.X C = send r.F r.P D := by
    funext i
    rw [send_apply,send_apply]
    by_cases hi : i ∈ r.I
    · rw [r.g.pure_respects r.pure i (r.silent i hi),r.silent i hi,zero_mul,zero_mul]
    have t := (p.fits_iff _ _ _).mp (h i hi)
    have q : r.F.right i C = r.ratio i * r.F.right i D := by
      unfold C D
      simp only [map_sub,map_smul,smul_eq_mul]
      linear_combination -t
    rw [q,← mul_assoc,ratio,mul_div_cancel₀ _ (r.active_nonzero i hi)]
  have z := r.pair_rows e
  have k : vecMul r.y C - p.t 4 • vecMul r.y D = 0 := by rw [z.2,z.1,smul_zero,sub_self]
  have w : (p.factor * (p.t 4 - p.t 5)) • vecMul r.y A = 0 := by
    unfold C D at k
    rw [vecMul_sub,vecMul_smul,vecMul_smul,vecMul_sub,vecMul_smul] at k
    rw [← k]
    module
  exact (smul_eq_zero.mp w).resolve_left (mul_ne_zero p.factor_ne (p.apart (by decide)))

def agreement (q : s.Six a) : Set (Fin n) := {i | p.tag i = q.tag i}

theorem common_kernel (q : s.Six a) (f : r.F = s.F)
    (u : r.I = s.I) : ∃ A : Mat4, A ≠ 0 ∧
    ∀ {t : Radial n} (w : t.Six a), r.F = t.F → r.I = t.I → p.agreement q = p.agreement w →
      vecMul t.y A = 0 := by
  obtain ⟨B,D,h,ne,k⟩ := p.meet q
  refine ⟨_,ne,?_⟩
  intro t w ft ut ag
  apply w.vanishes _ (p.back B)
  intro i hi
  have n : i ∉ r.I := by rwa [ut]
  have z := q.tagged D i (by rwa [← u])
  rw [← f,← h,← k] at z
  rw [← ft]
  exact fits_three (p.tagged B i n) z (fun e => (Set.ext_iff.mp ag i).mp e)

end Rank41.Radial.Six

#print axioms Rank41.Radial.Six.vanishes
#print axioms Rank41.Radial.Six.common_kernel
