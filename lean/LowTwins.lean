import CompareFlags

/-! # Both orientations have at most fifteen simultaneous dimensions -/

noncomputable section
namespace Rank41.Radial
open Module Matrix Rank41.Incidence
variable {n : ℕ} (r : Radial n)

open Restriction Pencil

open Filter Topology
open scoped Matrix.Norms.Elementwise


def axisWalls (F : Square ℂ (Fin n)) (k : Fin n × Fin n × Set (Fin n)) :=
  bothInto (entries (F.left k.1)) (entries (F.left k.2.1)) (blindAll (reflect F) k.2.2)

variable {r s : Radial 40}

theorem Mirror.visible (m : r.Mirror s) (f : r.BroadColumns)
    (h : Outside (axisWalls r.F) r.y) : r.VisibleAxes s := by
  have k : Outside (fun i => bothInto (entries r.A) (entries r.N) (blindAll s.F i)) r.y := by
    rw [m.flip]
    exact fun a => h (r.i,r.j,a)
  unfold VisibleAxes
  filter_upwards [good_line (H := blindAll s.F) f k] with t ht
  exact sees_of_outside s.correct ht

theorem HighFlag.shift (a : r.HighFlag s) (h : Outside (axisWalls r.F) r.y) :
    ∀ᶠ t in 𝓝 (0 : ℂ), ∃ u v : Radial 40, s.Turn v t ∧ u.HighFlag v := by
  have ct := cont_step r.y s.p
  have e := step_zero r.y s.p
  have m := a.toMirror
  have high := (m.opposite a.chosen a.other a.large).1
  filter_upwards [m.reverse.turn a.other a.chosen,h.along ct e,
    MaximalAt.along a.screen ct e] with t q g l
  obtain ⟨v,u,k,j,v₀,u₀,F,i,p⟩ := q
  have eq : u.y = step r.y s.p t := by rw [j.sy,k.x,m.sx]
  have b : u.BroadColumns := by
    rw [BroadColumns,A,N,F,i,p]
    exact a.broad
  have d : 16 ≤ finrank ℂ v.simult := high.trans_eq k.s_eq
  refine ⟨u,v,k,j.reverse,u₀,v₀,(j.opposite v₀ u₀ d).1,b,?_,?_,j.reverse.visible b ?_⟩
  · rw [F,eq]
    exact l
  · rw [k.F,k.y]
    exact a.second
  · rw [F,eq]
    exact g

theorem HighFlag.impossible (a : r.HighFlag s) (h : Outside (axisWalls r.F) r.y) : False := by
  have k := (a.shift h).filter_mono (nhdsWithin_le_nhds (s := ({0} : Set ℂ)ᶜ))
  have nz : ∀ᶠ t in 𝓝[≠] (0 : ℂ), t ≠ 0 := self_mem_nhdsWithin
  obtain ⟨t,⟨u,v,j,c⟩,nt⟩ := (k.and nz).exists
  obtain ⟨b,⟨x,y,p,d⟩,nb,ne⟩ :=
    (k.and (nz.and ((eventually_cofinite_ne t).filter_mono
      (nhdsNE_le_cofinite 0)))).exists
  exact a.no_three c d j p nt nb ne

theorem Mirror.both_small (m : r.Mirror s) (o : r.Selected) (p : s.Selected)
    (f : r.BroadColumns) (a : Screened r.F r.y) (b : Screened s.F s.y)
    (h : Outside (axisWalls r.F) r.y) :
    finrank ℂ r.simult ≤ 15 ∧ finrank ℂ s.simult ≤ 15 := by
  have k : finrank ℂ r.simult ≤ 15 := by
    by_contra! large
    exact HighFlag.impossible ⟨m,o,p,large,f,a,b,m.visible f h⟩ h
  refine ⟨k,?_⟩
  by_contra! large
  have := (m.reverse.opposite p o large).1
  omega

theorem low_twins {κ : Type} [Finite κ]
    (P : Square ℂ (Fin 40) → V → Prop) (pP : ∀ F, Selectable (P F))
    (L : Square ℂ (Fin 40) → κ → Submodule ℂ V)
    (F : Square ℂ (Fin 40)) (h : Correct F) :
    ∃ r s : Radial 40, r.Twin s ∧ r.Selected ∧ s.Selected ∧ r.BroadColumns ∧
      finrank ℂ r.simult ≤ 15 ∧ finrank ℂ s.simult ≤ 15 ∧
      P r.F r.y ∧ P s.F s.y ∧ Outside (L r.F) r.y ∧ Outside (L s.F) s.y := by
  obtain ⟨r,s,m,o,p,f,⟨a,x⟩,⟨b,y⟩,k,j⟩ := selected_twins
    (fun G z => Screened G z ∧ P G z) (fun G => (screened_selectable G).and (pP G))
    (fun G => Sum.elim (axisWalls G) (L G)) F h
  obtain ⟨d,e⟩ := m.toMirror.both_small o p f a b (fun i => k (.inl i))
  exact ⟨r,s,m,o,p,f,d,e,x,y,fun i => k (.inr i),fun i => j (.inr i)⟩

end Rank41.Radial

#print axioms Rank41.Radial.low_twins
#print axioms Rank41.Radial.HighFlag.impossible
