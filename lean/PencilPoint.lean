import DualPair
import GeneralPoint

/-! # Maximizing the open conditions on a doubly regular chart -/

noncomputable section
namespace Rank41.Pencil
open Module Matrix Rank41.Incidence

open CoefficientRankSum RectangularCompletion


open Filter Topology

variable {ι : Type} [Fintype ι] {F : Square ℂ ι} {A N : LabelRead} {x y : V}

structure Point (F : Square ℂ ι) (A N : LabelRead) (x y : V) : Prop extends Chart A N x y where
  maximal : ∀ u v, Chart A N u v → flags F x y ⊆ flags F u v → flags F u v ⊆ flags F x y

theorem maximize_chart (F : Square ℂ ι) (h : Chart A N x y) : ∃ a b, Point F A N a b := by
  let S : Set (Set (ι ⊕ Set ι)) :=
    {s | ∃ u v, Chart A N u v ∧ flags F u v = s}
  have ne : S.Nonempty := ⟨_,x,y,h,rfl⟩
  obtain ⟨s,⟨u,v,r,rfl⟩,m⟩ := Set.Finite.exists_maximalFor id S (Set.toFinite _) ne
  exact ⟨u,v,r,fun i j t => m ⟨i,j,t,rfl⟩⟩

theorem Point.along (p : Point F A N x y) {u v : ℂ → V}
    (cu : Continuous u) (cv : Continuous v) (ux : u 0 = x) (vy : v 0 = y)
    (onA : ∀ t, A (vecMulVec (u t) (v t)) = 0)
    (onN : ∀ t, N (vecMulVec (u t) (v t)) = 0) :
    ∀ᶠ t in 𝓝 (0 : ℂ), Point F A N (u t) (v t) ∧ flags F (u t) (v t) ⊆ flags F x y := by
  have c : ∀ᶠ t in 𝓝 (0 : ℂ), Full (evalCol A (v t)) (evalCol N (v t)) :=
    Full.along (F := fun t => evalCol A (v t)) (G := fun t => evalCol N (v t))
      (by rw [vy]; exact p.col)
      (fun _ => cont_outer _ continuous_const cv) (fun _ => cont_outer _ continuous_const cv)
  have r : ∀ᶠ t in 𝓝 (0 : ℂ), Full (evalRow A (u t)) (evalRow N (u t)) :=
    Full.along (F := fun t => evalRow A (u t)) (G := fun t => evalRow N (u t))
      (by rw [ux]; exact p.row)
      (fun _ => cont_outer _ cu continuous_const) (fun _ => cont_outer _ cu continuous_const)
  have keep := persistent F cu cv
  rw [ux,vy] at keep
  filter_upwards [c,r,keep] with t ct rt ht
  have ch : Chart A N (u t) (v t) := ⟨onA t,onN t,ct,rt⟩
  exact ⟨⟨ch,fun a b q k => (p.maximal a b q (ht.trans k)).trans ht⟩,p.maximal _ _ ch ht⟩

theorem Point.move (p : Point F A N x y) (b : V) :
    ∀ᶠ t in 𝓝 (0 : ℂ), ∃ u, Point F A N u (step y b t) ∧ flags F u (step y b t) ⊆ flags F x y := by
  obtain ⟨d,e,c,fr⟩ := p.toChart.frame
  let a := Incidence.lift A N x d e b
  obtain ⟨ha,hn⟩ := lift_eq fr b
  have ev := p.along (cont_path A N x y d e a b) (cont_step y b)
    (path_zero fr a b) (step_zero _ _) (fun t => (stays fr ha hn t).1)
      (fun t => (stays fr ha hn t).2)
  filter_upwards [ev] with _ h using ⟨_,h⟩

theorem Point.detects (p : Point F A N x y) : Detects F y := by
  intro B hB
  by_cases eq : vecMul y B = 0
  · obtain ⟨b,hb⟩ := detect_row hB
    obtain ⟨t,⟨u,_,k⟩,ht⟩ := ((eventually_nhdsWithin_of_eventually_nhds
      (s := {0}ᶜ) (p.move b)).and
      (show ∀ᶠ t in 𝓝[≠] (0 : ℂ), t ≠ 0 from self_mem_nhdsWithin)).exists
    have good : vecMul (step y b t) B ≠ 0 := by
      rw [step,add_vecMul,smul_vecMul,eq,zero_add]
      exact smul_ne_zero ht hb
    exact k (a := Sum.inr {i | F.right i B = 0}) ⟨B,good,fun _ h => h⟩
  · exact ⟨B,eq,fun _ h => h⟩

end Rank41.Pencil

#print axioms Rank41.Pencil.Point.along
#print axioms Rank41.Pencil.Point.detects
