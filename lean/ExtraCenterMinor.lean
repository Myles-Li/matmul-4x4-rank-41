import ExtraFixedRows

/-! # The exceptional cofactor at the chosen parameter -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter

open Poles
variable {r : Radial 40} {s : Split r} {b : V} {B : r.pairSpace} {J : Finset (Fin 40)}


namespace Face
variable (p : Face s) (f : Arc s)

theorem cofactor_cut {k : Fin 4 → T} {a : ℂ} {m : ℕ} {L : Mat4}
    (el : Eligible (entries r.A) (entries r.N)) (h : p.Chosen f a k m)
    (l : L ∈ s.remaining) (j : Fin 4) :
    p.c ⬝ᵥ cofactor (f.table k a) L j = 0 ∨ vecMul p.c (r.panel (f.a+a • f.b) (k j)) = 0 := by
  let P := f.table k a
  have q (i) (n : i ≠ 0) : vecMul p.c (r.panel (f.a+a • f.b) (k i)) = 0 := by
    obtain ⟨u,v⟩ := h.2.1 i n
    rw [← v]
    exact p.base_zero f.trial el _ _
  by_cases n : j = 0
  case neg => exact Or.inr (q j n)
  subst j
  left
  have e (i) (n : i ≠ 0) : P.col i ⬝ᵥ p.v = 0 := by
    change vecMul f.b (s.H (f.a+a • f.b) (f.u a) (k i)) ⬝ᵥ p.v = 0
    rw [← dotProduct_mulVec,p.narrow f.trial el (f.finite a) (f.line.free_at a) (q i n),
      dotProduct_zero]
  have ne : P.col 0 ⬝ᵥ p.v ≠ 0 := by
    intro z
    have u : Submodule.span ℂ (Set.range (f.takeRow a ∘ k)) ≤ perp p.v := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      change p.v ⬝ᵥ P.col i = 0
      rw [dotProduct_comm]
      by_cases n : i = 0
      · rwa [n]
      exact e i n
    have v := Submodule.finrank_mono u
    rw [finrank_span_eq_card h.1,Fintype.card_fin,perp_dim p.nv] at v
    contradiction
  let D := (dotLeft p.c).comp (atCol p.v)
  have v (x y : V) : D (vecMulVec x y) = (p.c ⬝ᵥ x) * (y ⬝ᵥ p.v) := by
    change p.c ⬝ᵥ vecMulVec x y *ᵥ p.v = _
    rw [dotProduct_mulVec,vecMul_vecMulVec,smul_dotProduct,smul_eq_mul]
  have w := congrArg D (cofactor_total P L)
  rw [map_sum,map_smul,show D L = 0 from p.cut _ l,smul_zero] at w
  simp_rw [v] at w
  rw [Finset.sum_eq_single 0 (fun i _ n => by rw [e i n,mul_zero])
    (fun n => (n (Finset.mem_univ 0)).elim)] at w
  exact (mul_eq_zero.mp w).resolve_right ne

end Face

end Rank41.Extra

#print axioms Rank41.Extra.Face.cofactor_cut
