import PolesGood

/-! # Separation of finitely many linear readings on one pencil -/

noncomputable section
namespace Rank41.Poles
open Module Matrix Rank41.Incidence Radial Motion Extn
variable {n : ℕ} {r : Radial n}


open Pencil

section
variable {ι : Type} [Finite ι]

def Hits (L : ι → V →ₗ[ℂ] ℂ) (b : V) := ∀ i, (∃ x, L i x ≠ 0) → L i b ≠ 0

theorem avoid_readings (L : ι → V →ₗ[ℂ] ℂ) {P : V → Prop} (p : General P) :
    ∃ Q : V → Prop, General Q ∧ ∀ b, Q b → P b ∧ Hits L b := by
  let J := {i : ι // ∃ x, L i x ≠ 0}
  let K (i : J) := LinearMap.ker (L i)
  have n (i : J) : K i ≠ ⊤ := by
    intro e
    obtain ⟨x,nx⟩ := i.property
    exact nx (show x ∈ K i from e.symm ▸ Submodule.mem_top)
  exact ⟨_,p.avoid K n,fun _ h => ⟨h.1,fun i k => h.2 ⟨i,k⟩⟩⟩

def mixed (L : ι → V →ₗ[ℂ] ℂ) (b : V) (i : ι × ι) :=
  L i.2 b • L i.1 - L i.1 b • L i.2

structure Distinct (L : ι → V →ₗ[ℂ] ℂ) (a b : V) : Prop where
  lead : Hits L b
  nonparallel : Hits (mixed L b) a

omit [Finite ι] in
theorem Distinct.cross {L : ι → V →ₗ[ℂ] ℂ} {a b : V} (p : Distinct L a b)
    {i j : ι} (h : ∃ x, L i x ≠ 0 ∧ L j x = 0) (k : ∃ x, L j x ≠ 0)
    (t : ℂ) (e : L i (a+t • b) = 0) : L j (a+t • b) ≠ 0 := by
  intro z
  obtain ⟨x,m,n⟩ := h
  have s : mixed L b (i,j) x ≠ 0 := by
    change L j b * L i x - L i b * L j x ≠ 0
    rw [n,mul_zero,sub_zero]
    exact mul_ne_zero (p.lead j k) m
  apply p.nonparallel (i,j) ⟨_,s⟩
  change L j b * L i a - L i b * L j a = 0
  rw [map_add,map_smul,smul_eq_mul] at e z
  linear_combination L j b * e - L i b * z

end

abbrev Indices (n : ℕ) := Fin 4 × Fin n × Fin n

def measure (r : Radial n) (d : Fin 4) (i : Fin n) : V →ₗ[ℂ] ℂ :=
  (LinearMap.proj i).comp ((read r).comp (r.adjust.comp (rowOuter (Pi.single d 1))))

def deltas (r : Radial n) (j : Indices n) :=
  measure r j.1 j.2.1 - measure r j.1 j.2.2

theorem measure_eq (d : Fin 4) (i : Fin n) (b : V) :
    measure r d i b = read r (r.surface b (Pi.single d 1)) i := rfl

end Rank41.Poles

#print axioms Rank41.Poles.Distinct.cross
#print axioms Rank41.Poles.avoid_readings

