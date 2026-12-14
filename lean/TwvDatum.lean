import TwvLift
import ChartRanks

/-! # Raw words and simultaneous coefficients -/

noncomputable section
namespace Rank41.Twv
open Module Matrix Rank41.Incidence Rank41.Radial
variable {n : ℕ} {r : Radial n}


abbrev Form := V →ₗ[ℂ] Mat4 →ₗ[ℂ] Mat4
abbrev Datum (n : ℕ) := (V →ₗ[ℂ] Words n) × Form
abbrev Tensor (n : ℕ) := V →ₗ[ℂ] Datum n

variable (F : Square ℂ (Fin n)) (i j : Fin n)

def active (w : Words n) : Prop := w i = 0 ∧ w j = 0

def diag (M : Mat4) : Words n →ₗ[ℂ] Words n :=
  LinearMap.pi fun k => F.left k M • LinearMap.proj k

def raw (M : Mat4) := (out F).comp (diag F M)

def ev (B : Mat4) : Words n :=
  fun k => if k = i ∨ k = j then 0 else F.right k B

def decodeRow (M : Mat4) (s : Datum n) : V :=
  probe (LinearMap.proj 0) (raw F M (s.1 unit0) - s.2 unit0 M)

def OpenSlot (M : Mat4) := F.left i M = 0 ∧ F.left j M = 0

def Legal (s : Datum n) : Prop :=
  (∀ a, active i j (s.1 a)) ∧
  (∀ c x a, s.2 a (vecMulVec x c) = s.2 x (vecMulVec a c)) ∧
  (∀ c x : V, (∑ k : Fin 4, probe (LinearMap.proj k)
    (s.2 (Pi.single k 1) (vecMulVec x c))) = 0) ∧
  ∀ M, OpenSlot F i j M → ∀ a, raw F M (s.1 a) =
    vecMulVec a (decodeRow F M s) + s.2 a M

def blocks (M : Mat4) (T : Tensor n) : Mat4 :=
  Matrix.of fun k => decodeRow F M (T (Pi.single k 1))

def stack (M : Mat4) (T : Tensor n) : Words n :=
  ∑ k : Fin 4, (T (Pi.single k 1)).1 (M *ᵥ Pi.single k 1)

def Carries (T : Tensor n) (w : Words n) : Prop :=
  ∀ M, OpenSlot F i j M → diag F M w = ev F i j (blocks F M T) + stack M T

def Compatible (T : Tensor n) : Prop :=
  (∀ c, Legal F i j (T c)) ∧
  (∀ c d x a, (T c).2 a (vecMulVec x d) = (T d).2 a (vecMulVec x c)) ∧
  ∃ w, Carries F i j T w

theorem decode_add (M : Mat4) (u v : Datum n) :
    decodeRow F M (u+v) = decodeRow F M u + decodeRow F M v := by
  simp only [decodeRow,Prod.fst_add,Prod.snd_add,LinearMap.add_apply,map_add,map_sub]
  abel

theorem decode_smul (M : Mat4) (u : Datum n) (c : ℂ) :
    decodeRow F M (c • u) = c • decodeRow F M u := by
  change probe _ (raw F M (c • u.1 unit0) - c • u.2 unit0 M) = _
  rw [map_smul,← smul_sub,map_smul]
  rfl

theorem ev_add (A B : Mat4) : ev F i j (A+B) = ev F i j A + ev F i j B := by
  funext k
  simp [ev]
  split <;> simp

theorem ev_smul (A : Mat4) (c : ℂ) : ev F i j (c • A) = c • ev F i j A := by
  funext k
  simp [ev]

end Rank41.Twv

#print axioms Rank41.Twv.decode_add
#print axioms Rank41.Twv.decode_smul
