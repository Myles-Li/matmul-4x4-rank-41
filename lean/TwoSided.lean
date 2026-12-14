import StrongRadial
import WideSelection

/-! # Two-sided avoidance on the incidence chart -/

noncomputable section
namespace Rank41.Pencil
open Module Matrix Rank41.Incidence

open CoefficientRankSum RectangularCompletion

open Filter Topology


theorem tr_outer (x y : V) : trMat (vecMulVec x y) = vecMulVec y x := by
  ext i j
  exact mul_comm _ _

variable {ι κ τ : Type} [Fintype ι] {F : Square ℂ ι} {A N : LabelRead} {x y : V}

theorem Chart.flip (c : Chart A N x y) :
    Chart (A.comp trMat) (N.comp trMat) y x := by
  obtain ⟨d,e,a,b,f,g⟩ := c.col
  obtain ⟨u,v,h,i,j,k⟩ := c.row
  refine ⟨?_,?_,⟨u,v,?_,?_,?_,?_⟩,⟨d,e,?_,?_,?_,?_⟩⟩
  all_goals simp only [evalCol_apply,evalRow_apply,LinearMap.comp_apply,tr_outer]
  exact c.ax
  exact c.nx
  exact h
  exact i
  exact j
  exact k
  exact a
  exact b
  exact f
  exact g

def Outside (L : κ → Submodule ℂ V) (v : V) := ∀ i, v ∈ L i → L i = ⊤

theorem Outside.along [Finite κ] {L : κ → Submodule ℂ V} (p : Outside L y)
    {v : ℂ → V} (c : Continuous v) (z : v 0 = y) :
    ∀ᶠ t in 𝓝 (0 : ℂ), Outside L (v t) := by
  apply eventually_all.mpr
  intro i
  by_cases e : L i = ⊤
  · exact Eventually.of_forall fun _ _ => e
  have a : v 0 ∉ L i := by rw [z]; exact mt (p i) e
  have b : ∀ᶠ t in 𝓝 (0 : ℂ), v t ∉ L i :=
    c.continuousAt ((L i).closed_of_finiteDimensional.isOpen_compl.mem_nhds a)
  filter_upwards [b] with _ h using fun m => (h m).elim

theorem Point.two_sided [Finite κ] [Finite τ] (p : Point F A N x y)
    (L : κ → Submodule ℂ V) (H : τ → Submodule ℂ V) :
    ∃ u v, Point F A N u v ∧ Outside L u ∧ Outside H v := by
  let J := {j // H j ≠ ⊤}
  obtain ⟨b,⟨a,g⟩,ev⟩ := avoid_family (fun j : J => H j) (fun j => j.property)
    (P := fun b => ∃ a, Point F A N a b) y (fun w => by
      filter_upwards [p.move w] with _ h using ⟨_,h.choose_spec.1⟩)
  have hb : Outside H b := fun i h => by_contradiction fun n => ev ⟨i,n⟩ h
  let I := {i // L i ≠ ⊤}
  obtain ⟨u,⟨v,t,ov⟩,m⟩ := avoid_family (fun i : I => L i) (fun i => i.property)
    (P := fun u => ∃ v, Point F A N u v ∧ Outside H v) a (fun w => by
      obtain ⟨d,e,c,fr⟩ := g.toChart.flip.frame
      let l := Incidence.lift (A.comp trMat) (N.comp trMat) b d e w
      obtain ⟨ha,hn⟩ := lift_eq fr w
      have cv := cont_path (A.comp trMat) (N.comp trMat) b a d e l w
      have vz := path_zero fr l w
      have stay := g.along (cont_step a w) cv (step_zero _ _) vz
        (fun t => by simpa only [LinearMap.comp_apply,tr_outer] using (stays fr ha hn t).1)
        (fun t => by simpa only [LinearMap.comp_apply,tr_outer] using (stays fr ha hn t).2)
      filter_upwards [stay,hb.along cv vz] with _ ht h using ⟨_,ht.1,h⟩)
  exact ⟨u,v,t,fun i h => by_contradiction fun n => m ⟨i,n⟩ h,ov⟩

def rowDetect (F : Square ℂ ι) (s : Set ι) : Submodule ℂ V where
  carrier := {v | ∀ B : Mat4, (∀ i ∈ s, F.right i B = 0) → vecMul v B = 0}
  zero_mem' := by simp
  add_mem' := fun ha hb B h => by rw [add_vecMul,ha B h,hb B h,zero_add]
  smul_mem' := fun c _ ha B h => by rw [smul_vecMul,ha B h,smul_zero]

omit [Fintype ι] in
theorem detects_of_outside (o : Outside (rowDetect F) y) : Detects F y := by
  intro B hB
  obtain ⟨w,hw⟩ := detect_row hB
  by_contra! bad
  let s := {i | F.right i B = 0}
  have k : y ∈ rowDetect F s := by
    intro C hc
    by_contra ne
    obtain ⟨i,e,n⟩ := bad C ne
    exact n (hc i e)
  have z : w ∈ rowDetect F s := by rw [o s k]; exact Submodule.mem_top
  exact hw (z B (fun _ h => h))

end Rank41.Pencil

#print axioms Rank41.Pencil.Point.two_sided
#print axioms Rank41.Pencil.detects_of_outside
