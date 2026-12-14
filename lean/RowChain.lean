import DualWindows

/-! # Interchanging the two indices of a four-step window -/

noncomputable section
namespace Rank41.Radial
open Module Matrix Rank41.Incidence
variable {n : ℕ} (r : Radial n)

open Restriction Pencil


structure RowChain (h : Fin 4 → V) : Prop where
  e0 : (h 0,h 1) ∈ r.E
  e1 : (h 1,h 2) ∈ r.E
  e2 : (h 2,h 3) ∈ r.E
  whole : ∀ K : Submodule ℂ V, h 0 ∈ K → h 1 ∈ K → h 2 ∈ K → h 3 ∈ K → K = ⊤

theorem four_rows (gr : r.Graph) (d : finrank ℂ r.H = 3)
    (large : 7 ≤ finrank ℂ r.pairSpace) : ∃ h, r.RowChain h := by
  obtain ⟨Z,e⟩ := r.extend_lift gr
  obtain ⟨a,ma,na,mv,mu⟩ := r.chain_start Z d
  let v := Z a
  let u := Z v
  let w := Z u
  have ev := e _ ma
  have eu := e _ mv
  have ew := e _ mu
  refine ⟨![a,v,u,w],ev,eu,ew,?_⟩
  intro K ga gv gu gw
  have sub {b : V} {A : Submodule ℂ V} (m : b ∈ A) : ray b ≤ A :=
    (Submodule.span_singleton_le_iff_mem _ _).mpr m
  have mv' : v ∈ ray v := Submodule.mem_span_singleton_self _
  have mu' : u ∈ ray u := Submodule.mem_span_singleton_self _
  let R := ray a ⊔ ray v
  let S := R ⊔ ray u
  have x : finrank ℂ (ray a) = 1 := finrank_span_singleton na
  have y : finrank ℂ (ray a) < finrank ℂ R :=
    r.grow gr d large e (sub ma) x.ge le_sup_left (sub (Submodule.mem_sup_right mv'))
  have z : finrank ℂ R < finrank ℂ S :=
    r.grow gr d large e (sup_le (sub ma) (sub mv)) (by omega) le_sup_left
      (sup_le (sub (Submodule.mem_sup_left (Submodule.mem_sup_right mv')))
        (sub (Submodule.mem_sup_right mu')))
  have k : finrank ℂ S < finrank ℂ K :=
    r.grow gr d large e (sup_le (sup_le (sub ma) (sub mv)) (sub mu)) (by omega)
      (sup_le (sup_le (sub ga) (sub gv)) (sub gu))
      (sup_le (sup_le (sub gv) (sub gu)) (sub gw))
  apply Submodule.eq_top_of_finrank_eq
  exact le_antisymm K.finrank_le (show finrank ℂ V ≤ finrank ℂ K by rw [dimV]; omega)


theorem window_swap (g : r.Covered) {h} (p : r.RowChain h)
    (x : r.thirdPanel) (i j : Fin 4) :
    r.window (x,i) *ᵥ h j = r.window (x,j) *ᵥ h i := by
  have a : x.val ∈ r.firstPanel := x.property.1.1
  have b : r.nextTest x.val ∈ r.firstPanel := x.property.1.2
  have c : r.nextTest (r.nextTest x.val) ∈ r.firstPanel := x.property.2.2
  have h00 : r.window (x,1) *ᵥ h 0 = r.window (x,0) *ᵥ h 1 := r.test_eval g a p.e0
  have h01 : r.window (x,1) *ᵥ h 1 = r.window (x,0) *ᵥ h 2 := r.test_eval g a p.e1
  have h02 : r.window (x,1) *ᵥ h 2 = r.window (x,0) *ᵥ h 3 := r.test_eval g a p.e2
  have h10 : r.window (x,2) *ᵥ h 0 = r.window (x,1) *ᵥ h 1 := r.test_eval g b p.e0
  have h11 : r.window (x,2) *ᵥ h 1 = r.window (x,1) *ᵥ h 2 := r.test_eval g b p.e1
  have h12 : r.window (x,2) *ᵥ h 2 = r.window (x,1) *ᵥ h 3 := r.test_eval g b p.e2
  have h20 : r.window (x,3) *ᵥ h 0 = r.window (x,2) *ᵥ h 1 := r.test_eval g c p.e0
  have h21 : r.window (x,3) *ᵥ h 1 = r.window (x,2) *ᵥ h 2 := r.test_eval g c p.e1
  have h22 : r.window (x,3) *ᵥ h 2 = r.window (x,2) *ᵥ h 3 := r.test_eval g c p.e2
  have cases4 (a : Fin 4) : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by omega
  rcases cases4 i with rfl|rfl|rfl|rfl <;> rcases cases4 j with rfl|rfl|rfl|rfl <;>
    simp only [h00,h01,h02,h10,h11,h12,h20,h21,h22]

end Rank41.Radial

#print axioms Rank41.Radial.four_rows
#print axioms Rank41.Radial.window_swap
