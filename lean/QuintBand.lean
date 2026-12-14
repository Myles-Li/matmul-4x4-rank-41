import QuintFootprint

/-! # Adding mutually disjoint groups with scalar diagonal action -/

noncomputable section
namespace Rank41.Radial.Quint
open Module Matrix Rank41.Incidence Restriction Pencil
open CoefficientRankSum RectangularCompletion

variable {r s : Radial 40}

open Twv


open scoped Classical
def band {k : ℕ} (r : Radial 40) (f : Fin k → ℂ) :=
  Finset.univ.filter (fun i => i ∉ r.I ∧ ∃ j, r.ratio i = f j)

theorem in_band {k : ℕ} {f : Fin k → ℂ} {i : Fin 40} :
    i ∈ band r f ↔ i ∉ r.I ∧ ∃ j, r.ratio i = f j := by simp [band]

theorem away {k : ℕ} {f : Fin k → ℂ} {c : ℂ} (h : ∀ i, f i ≠ c) :
    Disjoint (band r f) (r.cohort c) := by
  apply Finset.disjoint_left.mpr
  intro i m n
  obtain ⟨_,j,u⟩ := in_band.mp m
  exact h j (u.symm.trans (r.cohort_mem.mp n).2)

theorem Located.widen {D : Code} {I J : Finset (Fin 40)}
    (l : Located D I) (m : I ⊆ J) : Located D J :=
  fun w h i n => l w h i (fun e => n (m e))

def Invariant (r : Radial 40) (D : Code) := ∀ w ∈ D, r.scale r.P w ∈ D

theorem Located.invariant {D : Code} {c : ℂ} (l : Located D (r.cohort c)) :
    Invariant r D := by
  intro w h
  have t : r.scale r.P w = c • w := by
    funext i
    change r.ratio i * w i = c * w i
    by_cases m : i ∈ r.cohort c
    · rw [(r.cohort_mem.mp m).2]
    rw [l _ h i m,mul_zero,mul_zero]
  rw [t]
  exact D.smul_mem _ h

theorem accumulate {A : Code} {k n : ℕ} {f : Fin k → ℂ} (h : Function.Injective f)
    (u : ∀ i, ∃ D ≤ A, Located D (r.cohort (f i)) ∧ n ≤ finrank ℂ D) :
    ∃ D ≤ A, Located D (band r f) ∧ Invariant r D ∧ k * n ≤ finrank ℂ D := by
  induction k with
  | zero =>
    refine ⟨⊥,bot_le,?_,?_,by simp⟩
    · rintro w (e : w = 0) i _
      rw [e,Pi.zero_apply]
    rintro w (e : w = 0)
    rw [e,map_zero]
    exact Submodule.zero_mem _
  | succ k ih =>
    let g := fun i : Fin k => f i.succ
    obtain ⟨D,d,l,p,b⟩ := ih (f := g) (h.comp (Fin.succ_injective k)) (fun i => u i.succ)
    obtain ⟨E,e,m,a⟩ := u 0
    have j : Disjoint (band r g) (r.cohort (f 0)) :=
      away fun i z => Fin.succ_ne_zero i (h z)
    refine ⟨D ⊔ E,sup_le d e,(l.add m).widen ?_,?_,?_⟩
    · intro i t
      rcases Finset.mem_union.mp t with t|t
      · obtain ⟨w,q,y⟩ := in_band.mp t
        exact in_band.mpr ⟨w,q.succ,y⟩
      exact in_band.mpr ⟨(r.cohort_mem.mp t).1,0,(r.cohort_mem.mp t).2⟩
    · intro w t
      obtain ⟨x,i,y,q,rfl⟩ := Submodule.mem_sup.mp t
      rw [map_add]
      exact Submodule.add_mem_sup (p x i) (m.invariant y q)
    rw [l.sum m j,Nat.succ_mul]
    exact Nat.add_le_add b a

end Rank41.Radial.Quint

#print axioms Rank41.Radial.Quint.accumulate
