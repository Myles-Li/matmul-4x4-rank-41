import ColSignal

/-! # Excluding a one-column tensor -/

noncomputable section
namespace Rank41.Column
open Module Matrix Rank41.Incidence

open Restriction Pencil Radial

open CoefficientRankSum RectangularCompletion
open Rank41.Cub
variable {F : Square ℂ (Fin 40)} {z h : V} {s : Finset (Fin 40)} {K : Submodule ℂ Mat4}


open Twv
variable {r : Radial 40} {u : Words 40} {R : Mat4 →ₗ[ℂ] V}

namespace Data
variable (d : Data r z u R)
include d

theorem subset (w : Finset (Fin 40)) (k : w ⊆ marks r u) :
    Cut r.F (common r z R) w z := by
  have p := d.cut
  exact ⟨p.correct,p.nz,p.large,p.kill,fun M m i hi => p.silent M m i
    (Finset.mem_union_right _ (k hi))⟩

theorem shallow (q : depth r z R = 0) : False := by
  obtain ⟨M,m,n⟩ := d.useful
  have e : reduceRow r R ⟨M,first_iff.mpr m⟩ ≠ 0 := n
  obtain ⟨i,g⟩ := d.packet.seven e (by rw [Fintype.card_coe];exact d.limits.2 q)
  rw [Fintype.card_coe] at i
  have l := d.subset _ (Finset.Subset.refl _)
  have := (l.six n (fun j h => g (output_mem j h)) (by omega)).1
  omega

theorem dense {M : firstSlot r} (x : column r z M = 0) (k : reduceRow r R M ≠ 0) :
    False := by
  have sz : Fintype.card ↥(marks r u) ≤ 10 := by rw [Fintype.card_coe]; exact d.limits.1
  obtain ⟨B,g,f,b,l⟩ := d.packet.decompose k x sz (by
    intro a ha na
    funext i
    exact d.joint_zero (M := a) ha na <| Finset.mem_union_right _ i.property)
  have p : Splitting (synth r u) B (signal r u M) (reduceRow r R M) := ⟨k,g,f,b,l⟩
  have bound := price_rank k _ p.line (F := r.F) (s := marks r u) (fun j h => output_mem j h)
  have low := p.count
  rw [Fintype.card_coe] at low
  have cut := d.subset _ (Finset.Subset.refl _)
  obtain ⟨d1,d2,d3⟩ := cut.output_count k
  have hi : 6 ≤ rk (synth r u) := by
    unfold rk at low ⊢
    by_contra! bad
    have a := d2 (by omega)
    have b := d3 (by omega)
    omega
  obtain ⟨all,J,j,n⟩ := p.equality hi sz
  let W := J.map (Function.Embedding.subtype (fun i => i ∈ marks r u))
  have sub : W ⊆ marks r u := by
    intro i m
    obtain ⟨x,_,rfl⟩ := Finset.mem_map.mp m
    exact x.property
  have e : ∀ i ∈ W, r.F.output i ∈ rowLine (reduceRow r R M) := by
    intro i m
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp m
    have v := n x hx
    rw [synth_single] at v
    exact ((rowLine _).smul_mem_iff ((marks_iff _).mp x.property).2).mp v
  have w : 6 ≤ W.card := by rw [Finset.card_map];exact j
  obtain ⟨six,eq⟩ := (d.subset W sub).six k e w
  have co : marks r u ⊆ W := by
    intro i h
    by_contra no
    have v := eq i no
    rw [turn_left] at v
    obtain ⟨o,z'⟩ := (marks_iff _).mp h
    exact mul_ne_zero (all ⟨i,h⟩) z' ((d.physical x o).trans v)
  have big := Finset.card_le_card co
  unfold rk at low hi
  omega

theorem impossible : False := by
  by_cases q : depth r z R = 0
  · exact d.shallow q
  obtain ⟨v,⟨M,m,rfl⟩,n⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (mt
    Submodule.finrank_eq_zero.mpr (show finrank ℂ ((silentSpace r z).map (reduceRow r R)) ≠ 0 from q))
  exact d.dense m n

end Data

theorem no_column (r : Radial 40) (two : r.I.card = 2)
    (e : Eligible (entries r.A) (entries r.N)) : Twv.NoColumn r := by
  intro z nz u R p q h
  exact Data.impossible (r := r) (z := z) (u := u) (R := R) ⟨two,e,nz,p,q,h⟩

end Rank41.Column

#print axioms Rank41.Column.no_column
