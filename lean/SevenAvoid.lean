import SevenSupport

/-! # Selecting a pencil that avoids finitely many lines -/

noncomputable section
namespace Rank41.Seven
open Module Matrix Rank41.Incidence Rank41.Radial
open Pencil Restriction Twv

variable {C : Submodule ℂ (End ℂ V)} {y : V}

variable {ι : Type} [Finite ι]

theorem miss_lines {A : Type} [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    (S : Submodule ℂ A) (d : finrank ℂ S = 3)
    (U : ι → Submodule ℂ A) (l : ∀ i, finrank ℂ (U i) ≤ 1) :
    ∃ W ≤ S, 2 ≤ finrank ℂ W ∧ ∀ i, ∀ x ∈ W, x ∈ U i → x = 0 := by
  let I := {i // U i ≠ ⊥}
  let K (i : I) := (U i.val).dualAnnihilator
  have a (i : I) : K i ≠ ⊤ := by
    obtain ⟨x,h,n⟩ := Submodule.exists_mem_ne_zero_of_ne_bot i.property
    obtain ⟨f,k,_⟩ := Submodule.exists_le_ker_of_notMem (show x ∉ (⊥ : Submodule ℂ A) from n)
    intro e
    have u : f ∈ K i := e.ge Submodule.mem_top
    exact k ((Submodule.mem_dualAnnihilator f).mp u _ h)
  obtain ⟨f,h⟩ := Submodule.exists_forall_notMem_of_forall_ne_top K a
  refine ⟨_,inf_le_left (b := LinearMap.ker f),?_,?_⟩
  · have b := balance S f
    have p := (S.map f).finrank_le
    rw [finrank_self] at p
    omega
  intro i x p q
  by_contra z
  have e : U i ≠ ⊥ := by
    intro e
    rw [e,Submodule.mem_bot] at q
    exact z q
  apply h ⟨i,e⟩
  exact (Submodule.mem_dualAnnihilator f).mpr fun y b =>
    line_comparison (l i) q z (show x ∈ LinearMap.ker f from p.2) b

def supportedIn (D : Submodule ℂ V) : Submodule ℂ (End ℂ V) where
  carrier := {T | LinearMap.range T ≤ D}
  zero_mem' := by rw [Set.mem_ofPred_eq,LinearMap.range_zero]; exact bot_le
  add_mem' {T U} h k := by
    rintro _ ⟨x,rfl⟩
    exact D.add_mem (h ⟨x,rfl⟩) (k ⟨x,rfl⟩)
  smul_mem' c T h := by
    rintro _ ⟨x,rfl⟩
    exact D.smul_mem _ (h ⟨x,rfl⟩)

theorem Net.inside (g : Net C y) {T : End ℂ V} (h : T ∈ localSpace C y) :
    LinearMap.range T ≤ perp y := by
  rintro _ ⟨x,rfl⟩
  change y ⬝ᵥ T x = 0
  rw [g.sym _ h.1,show T y = 0 from h.2,dotProduct_zero]

end Rank41.Seven

#print axioms Rank41.Seven.miss_lines
#print axioms Rank41.Seven.Net.inside
