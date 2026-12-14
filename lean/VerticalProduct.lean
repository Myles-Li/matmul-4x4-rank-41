import VerticalWidth

/-! # The detected mixed column must vanish -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r} {d : Chart t}
open CoefficientRankSum RectangularCompletion


namespace Vertical
variable (v : Vertical d)

theorem component {M : Mat4} (m : M ∈ v.input) {s : Datum 40} {x : Words 40}
    (h : Carries r.F r.i r.j (rowTerm v.z s) x)
    {j : V} {a : ℂ} (p : Seven.decodeAt r s M = a • j) {i : Fin 40}
    (k : i ∉ r.I) : r.F.left i M * x i = a * r.F.right i (vecMulVec v.z j) := by
  have u := congrFun (v.at_pure h m) i
  change _ = ev _ _ _ _ i at u
  have n : ¬(i = r.i ∨ i = r.j) := fun e => k (r.ij_subset (by simpa using e))
  rw [ev,if_neg n,p,vecMulVec_smul,map_smul,smul_eq_mul] at u
  exact u

theorem product {M N : Mat4} (m : M ∈ v.input) (p : N ∈ v.silent)
    {j : V} (nj : j ≠ 0) (blind : Blind r v.z v.silent (ray j)) {a b : ℂ}
    (x : Seven.decodeAt r v.s M = a • j) (y : Seven.decodeAt r v.w M = b • j)
    {u : r.pairSpace} (t' : u ∈ v.space) :
    N *ᵥ (a • rowColumn t d.f u + b • rowColumn t d.j u) = 0 := by
  obtain ⟨X,h⟩ := ((t.pool_iff _).mp v.ps).1.2.2
  obtain ⟨Y,k⟩ := ((t.pool_iff _).mp v.pw).1.2.2
  obtain ⟨l,c⟩ := ((t.pool_iff _).mp (show v.mixed u ∈ t.pool from t')).1.2.2
  obtain ⟨w,e⟩ := Submodule.mem_span_singleton.mp
    (blind.extends_line (v.residual_reads c) v.nz (in_ray j) nj ⟨N,p,rfl⟩)
  let A := v.lift (N *ᵥ rowColumn t d.f u)
  let B := v.lift (N *ᵥ rowColumn t d.j u)
  let P := w • M + a • A + b • B
  have f : send r.F P (vecMulVec v.z j) = 0 := by
    funext i
    rw [send_apply]
    change _ = (0 : ℂ)
    by_cases q : i ∈ r.I
    · have g : P ∈ firstSlot r := (firstSlot r).add_mem ((firstSlot r).add_mem
        ((firstSlot r).smul_mem _ m.1) ((firstSlot r).smul_mem _ (v.lift_mem _)))
        ((firstSlot r).smul_mem _ (v.lift_mem _))
      have s := first_iff.mp g
      rw [t.cov _ s.1 s.2 i (r.silent _ q),zero_mul]
    by_cases s : r.F.right i (vecMulVec v.z j) = 0
    · rw [s,mul_zero]
    have z : r.F.left i N = 0 := by
      by_contra r
      exact s (blind.invisible p r j (in_ray j))
    have g := congrFun (v.relation c h k p.1.1 p.1.2 p.2) i
    have o : ¬(i = r.i ∨ i = r.j) := fun r' => q (r.ij_subset (by simpa using r'))
    change r.F.left i N * l i = ev _ _ _ (vecMulVec v.z (v.residual u N)) i +
      r.F.left i A * X i + r.F.left i B * Y i at g
    rw [z,zero_mul,ev,if_neg o,← e,vecMulVec_smul,map_smul,smul_eq_mul] at g
    have d₁ := v.component m h x q
    have d₂ := v.component m k y q
    simp only [P,map_add,map_smul,smul_eq_mul]
    linear_combination -r.F.left i M * g - r.F.left i A * d₁ - r.F.left i B * d₂
  have z := recover _ r.correct P (vecMulVec v.z j)
  rw [f,map_zero,mul_vecMulVec,eq_comm,vecMulVec_eq_zero] at z
  have e' := z.resolve_right nj
  simp only [P,A,B,add_mulVec,smul_mulVec,v.lift_at,show M *ᵥ v.z = 0 from m.2,
    smul_zero,zero_add] at e'
  rwa [mulVec_add,mulVec_smul,mulVec_smul]

end Vertical

end Rank41.Ten

#print axioms Rank41.Ten.Vertical.product
