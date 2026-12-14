import FourZeros

/-!
# Radial data on a two-read chart
The transfer arguments use a radial pair of first matrices x yᵀ and p yᵀ.
We retain the full coordinate space and enforce the inactive coordinates in S.
-/

noncomputable section
namespace Rank41
open Module Matrix Incidence

structure Radial (n : ℕ) where
  F : Square ℂ (Fin n)
  correct : Correct F
  i : Fin n
  j : Fin n
  x : V
  y : V
  d : V
  e : V
  c : V
  g : GeneralPoint F i j x y d e c
  p : V
  q : V →ₗ[ℂ] ℂ
  pure : Pure (F.left i) (F.left j) x y d e p q
  v : V
  yv : y ⬝ᵥ v = 1
  fills : ∀ M, ∃ w, out F w = M ∧ ∀ k ∈ zeros F (vecMulVec x y), w k = 0

namespace Radial
variable {n : ℕ}

theorem choose (G : Square ℂ (Fin n)) (h : Correct G) (hn : n ≤ 36) :
    ∃ g : Radial n, g.F = G := by
  obtain ⟨i,j,x,y,d,e,c,g⟩ := choose_general_point G h (by rw [Fintype.card_fin]; omega)
  obtain ⟨p,q,P⟩ := Pure.choose g.toFrame
  obtain ⟨v,yv⟩ := normalized_dot g.toFrame.right_ne
  have few := few_zeros h g (by simpa using hn)
  exact ⟨⟨G,h,i,j,x,y,d,e,c,g,p,q,P,v,yv,restricted_output G h _ (by omega)⟩,rfl⟩

variable (r : Radial n)

abbrev A := r.F.left r.i
abbrev N := r.F.left r.j
abbrev X := vecMulVec r.x r.y
abbrev P := vecMulVec r.p r.y
abbrev I := zeros r.F r.X
abbrev S := outKer r.F r.I
abbrev U := RowsOff r.y

theorem ij_subset : ({r.i,r.j} : Finset (Fin n)) ⊆ r.I := by
  intro a ha
  rcases Finset.mem_insert.mp ha with rfl | h
  · exact (mem_zeros _ _).mpr r.g.ax
  · rw [Finset.mem_singleton.mp h]
    exact (mem_zeros _ _).mpr r.g.nx

theorem ij_size : ({r.i,r.j} : Finset (Fin n)).card = 2 := by
  have ne : r.i ≠ r.j := fun h => r.g.toFrame.distinct (congrArg r.F.left h)
  simp [ne]

theorem size : 2 ≤ r.I.card := r.ij_size ▸ Finset.card_le_card r.ij_subset

theorem silent : Silent r.F r.X r.I := fun k hk => (mem_zeros _ k).mp hk

theorem covers (two : r.I.card = 2) (L : M4 ℂ) (hi : r.A L = 0) (hj : r.N L = 0) :
    Respects r.F r.X L := by
  have eq := Finset.eq_of_subset_of_card_le r.ij_subset (r.ij_size.symm ▸ two.le)
  intro a ha
  have z : a ∈ r.I := (mem_zeros _ _).mpr ha
  rw [← eq] at z
  rcases Finset.mem_insert.mp z with rfl | h
  · exact hi
  · rw [Finset.mem_singleton.mp h]
    exact hj

theorem dimS : 16 + r.I.card + finrank ℂ r.S = n := by
  simpa only [Fintype.card_fin] using outKer_dim_of_fill r.F r.I r.fills

theorem dimU : finrank ℂ r.U = 12 := rowsOff_dim r.g.toFrame.right_ne

theorem memS (w : Word ℂ (Fin n)) :
    w ∈ r.S ↔ out r.F w = 0 ∧ ∀ k ∈ r.I, w k = 0 :=
  outKer_mem _ _ _

theorem pne : r.p ≠ 0 := by
  intro h
  exact r.pure.qp (by rw [h,map_zero])

theorem xinj : Function.Injective (send r.F r.X) :=
  weighted_injective _ r.correct r.g.toFrame.left_ne r.g.detects

theorem pinj : Function.Injective (send r.F r.P) :=
  weighted_injective _ r.correct r.pne r.g.detects

def scale (L : M4 ℂ) : Word ℂ (Fin n) →ₗ[ℂ] Word ℂ (Fin n) :=
  LinearMap.pi fun k => (r.F.left k L / r.F.left k r.X) • LinearMap.proj k

def decode (L : M4 ℂ) := (out r.F).comp (r.scale L)

@[simp] theorem scale_apply (L : M4 ℂ) (w : Word ℂ (Fin n)) (k : Fin n) :
    r.scale L w k = (r.F.left k L / r.F.left k r.X) * w k := rfl

theorem scale_x (L : M4 ℂ) (hl : Respects r.F r.X L) (B : M4 ℂ) :
    r.scale L (send r.F r.X B) = send r.F L B := by
  funext k
  rw [scale_apply,send_apply,send_apply,← mul_assoc]
  by_cases h : r.F.left k r.X = 0
  · simp [hl k h]
  rw [div_mul_cancel₀ _ h]

theorem scale_exchange (L T B : M4 ℂ) :
    r.scale L (send r.F T B) = r.scale T (send r.F L B) := by
  funext k
  simp only [scale_apply,send_apply,div_eq_mul_inv]
  ring

theorem decode_x (L : M4 ℂ) (hl : Respects r.F r.X L) (B : M4 ℂ) :
    r.decode L (send r.F r.X B) = L * B := by
  rw [decode,LinearMap.comp_apply,scale_x _ _ hl,recover _ r.correct]

theorem decode_exchange (L T B : M4 ℂ) :
    r.decode L (send r.F T B) = r.decode T (send r.F L B) := by
  rw [decode,decode,LinearMap.comp_apply,LinearMap.comp_apply,scale_exchange]

def pairSpace : Submodule ℂ (M4 ℂ) := LinearMap.ker (defect r.F r.X r.P)

theorem pair_mem (B : M4 ℂ) :
    B ∈ r.pairSpace ↔ ∃ C, send r.F r.X C = send r.F r.P B := by
  rw [pairSpace,LinearMap.mem_ker,defect_zero]

theorem pair_rows {B C : M4 ℂ} (eq : send r.F r.X C = send r.F r.P B) :
    vecMul r.y B = 0 ∧ vecMul r.y C = 0 := by
  have hit := congrArg (out r.F) eq
  rw [recover _ r.correct,recover _ r.correct,vecMulVec_mul,vecMulVec_mul] at hit
  have hB : vecMul r.y B = 0 := by
    funext k
    have ek : vecMul r.y C k • r.x = vecMul r.y B k • r.p := by
      funext j
      have e := congrArg (fun M : M4 ℂ => M j k) hit
      simp only [Pi.smul_apply,smul_eq_mul]
      rw [mul_comm,mul_comm _ (r.p j)]
      exact e
    have h := congrArg r.q ek
    simp [r.pure.qx,r.pure.qp] at h
    exact h
  rw [hB,vecMulVec_zero,vecMulVec_eq_zero] at hit
  exact ⟨hB,hit.resolve_left r.g.toFrame.left_ne⟩

theorem pair_le : r.pairSpace ≤ r.U := by
  intro B h
  obtain ⟨C,hC⟩ := (r.pair_mem B).mp h
  exact (r.pair_rows hC).1

theorem exchange_pair {B C : M4 ℂ} (eq : send r.F r.X C = send r.F r.P B)
    (L : M4 ℂ) (hl : Respects r.F r.X L) :
    r.decode r.P (send r.F L B) = L * C := by
  rw [decode_exchange,← eq,decode_x _ _ hl]

end Radial
end Rank41

#print axioms Rank41.Radial.choose
#print axioms Rank41.Radial.pair_rows
