import NodeTags

/-! # A finite family of exceptional subspaces for the three-row graph -/

noncomputable section
namespace Rank41.Radial
open Module Matrix Rank41.Incidence
variable {n : ℕ} (r : Radial n)

open Restriction Pencil


theorem wall_exists (F : Square ℂ (Fin n)) (I : Finset (Fin n)) (a : Fin 6 → V) :
    ∃ H : Set (Fin n) → Submodule ℂ V, ∀ r : Radial n, r.F = F → r.I = I →
      Outside H r.y → r.Six a → False := by
  classical
  by_cases h : ∃ u : Radial n, u.F = F ∧ u.I = I ∧ Nonempty (u.Six a)
  · obtain ⟨u,f,i,⟨p⟩⟩ := h
    have b (S : Set (Fin n)) : ∃ A : Mat4, A ≠ 0 ∧ ∀ (t : Radial n) (w : t.Six a),
        u.F = t.F → u.I = t.I → p.agreement w = S → vecMul t.y A = 0 := by
      by_cases e : ∃ (s : Radial n) (q : s.Six a), u.F = s.F ∧ u.I = s.I ∧ p.agreement q = S
      · obtain ⟨s,q,m,j,rfl⟩ := e
        obtain ⟨A,n,c⟩ := p.common_kernel q m j
        exact ⟨A,n,fun t w ht kt v => c w ht kt v.symm⟩
      exact ⟨1,one_ne_zero,fun t w ht kt v => False.elim (e ⟨t,w,ht,kt,v⟩)⟩
    choose A c d using b
    refine ⟨fun S => LinearMap.ker (A S).vecMulLinear,?_⟩
    intro t ft it o w
    let S := p.agreement w
    have m := o S (d S t w (f.trans ft.symm) (i.trans it.symm) rfl)
    obtain ⟨z,nz⟩ := detect_row (c S)
    exact nz (show z ∈ LinearMap.ker (A S).vecMulLinear from m.ge Submodule.mem_top)
  exact ⟨fun _ => ⊤,fun t ft it _ w => h ⟨t,ft,it,⟨w⟩⟩⟩

def graphWalls (F : Square ℂ (Fin n))
    (w : Finset (Fin n) × (Fin 6 → Finset (Fin n)) × Set (Fin n)) : Submodule ℂ V :=
  (wall_exists F w.1 (rowChoice F ∘ w.2.1)).choose w.2.2

theorem graph_three (g : r.Strong) (m : n ≤ 40) (gr : r.Graph)
    (d : finrank ℂ r.H = 3) (e : finrank ℂ r.E = 3) (j : finrank ℂ r.J ≤ 5)
    (o : Ordinary r.F r.y) (two : r.I.card = 2) (l : Outside (graphWalls r.F) r.y) :
    finrank ℂ r.pairSpace ≤ 6 := by
  by_contra! high
  obtain ⟨s,⟨p⟩⟩ := r.six_fixed g m gr d e j high o two
  exact (wall_exists r.F r.I (rowChoice r.F ∘ s)).choose_spec r rfl rfl
    (fun S => l (r.I,s,S)) p

end Rank41.Radial

#print axioms Rank41.Radial.graph_three
