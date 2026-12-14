import VaryRank
import TwoSided

/-! # Simultaneous maximal ranks on the two projections of a chart -/

noncomputable section
namespace Rank41.Pencil
open Module Matrix Rank41.Incidence

open Filter Topology


open Motion

variable {X Y κ : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [FiniteDimensional ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]

theorem rank_open (A : V →ₗ[ℂ] X →ₗ[ℂ] Y) (u : ℂ → V)
    (hu : Continuous u) {x : V} (e : u 0 = x) :
    ∀ᶠ t in 𝓝 (0 : ℂ), rk (A x) ≤ rk (A (u t)) := by
  let B := LinearMap.toContinuousLinearMap.toLinearMap.comp A
  have h := (isOpen_setOfPred_nat_le_rank (𝕜 := ℂ) (E := X) (F := Y) (rk (A x)))
  have w : B (u 0) ∈ {f : X →L[ℂ] Y | ↑(rk (A x)) ≤ (f : X →ₗ[ℂ] Y).rank} := by
    rw [e]
    change ↑(finrank ℂ (LinearMap.range (A x))) ≤ Module.rank ℂ (LinearMap.range (A x))
    rw [finrank_eq_rank]
  filter_upwards [(B.continuous_of_finiteDimensional.comp hu).continuousAt
      (h.mem_nhds w)] with t ht
  change ↑(rk (A x)) ≤ Module.rank ℂ (LinearMap.range (A (u t))) at ht
  rw [← finrank_eq_rank] at ht
  exact_mod_cast ht

def MaximalAt (A : κ → V →ₗ[ℂ] X →ₗ[ℂ] Y) (x : V) :=
  ∀ i y, rk (A i y) ≤ rk (A i x)

variable [Finite κ] {A : κ → V →ₗ[ℂ] X →ₗ[ℂ] Y}

theorem MaximalAt.along {x : V} (p : MaximalAt A x)
    {u : ℂ → V} (h : Continuous u) (e : u 0 = x) :
    ∀ᶠ t in 𝓝 (0 : ℂ), MaximalAt A (u t) := by
  apply eventually_all.mpr
  intro i
  filter_upwards [rank_open (A i) u h e] with t l using fun y => (p i y).trans l

theorem maximize_open (A : κ → V →ₗ[ℂ] X →ₗ[ℂ] Y) (P : V → Prop)
    (ne : ∃ b, P b) (move : ∀ y, P y → ∀ v, ∀ᶠ t in 𝓝 (0 : ℂ), P (step y v t)) :
    ∃ b, P b ∧ MaximalAt A b := by
  classical
  let val (b : V) (i : κ) : Fin (finrank ℂ X + 1) :=
    ⟨rk (A i b),Nat.lt_succ_of_le (A i b).finrank_range_le⟩
  let D := val '' {b | P b}
  obtain ⟨u,hu⟩ := ne
  have hn : D.Nonempty := ⟨_,u,hu,rfl⟩
  obtain ⟨_,⟨b,hb,rfl⟩,max⟩ := Set.Finite.exists_maximal (Set.toFinite D) hn
  refine ⟨b,hb,fun i v => ?_⟩
  have a : ∀ᶠ t in 𝓝 (0 : ℂ), val b ≤ val (step b (-v) t) := by
    simp only [Pi.le_def]
    apply eventually_all.mpr
    intro j
    exact rank_open _ _ (cont_step b (-v)) (step_zero _ _)
  have up := (keep_rank (A i v) (A i b)).filter_mono (nhdsNE_le_cofinite 0)
  obtain ⟨t,⟨h,g⟩,p⟩ := ((eventually_nhdsWithin_of_eventually_nhds
    ((move b hb (-v)).and a)).and up).exists
  apply p.trans
  have e : A i b - t • A i v = A i (step b (-v) t) := by
    simp only [step,map_add,map_smul,map_neg,smul_neg,sub_eq_add_neg]
  rw [e]
  exact max ⟨_,h,rfl⟩ g i


/-- Conditions accessible along every line through an open point. -/
structure Selectable (P : V → Prop) : Prop where
  choose : ∀ Q : V → Prop, (∃ b, Q b) →
    (∀ y, Q y → ∀ v, ∀ᶠ t in 𝓝 (0 : ℂ), Q (step y v t)) → ∃ b, Q b ∧ P b
  along : ∀ {x}, P x → ∀ {u : ℂ → V}, Continuous u → u 0 = x → ∀ᶠ t in 𝓝 (0 : ℂ), P (u t)

theorem Selectable.and {P Q : V → Prop} (h : Selectable P) (k : Selectable Q) :
    Selectable (fun x => P x ∧ Q x) := by
  constructor
  · intro R e t
    obtain ⟨x,⟨r,p⟩,q⟩ := k.choose _ (h.choose R e t)
      (fun y u v => (t y u.1 v).and (h.along u.2 (cont_step _ _) (step_zero _ _)))
    exact ⟨x,r,p,q⟩
  exact fun f _ u e => (h.along f.1 u e).and (k.along f.2 u e)

theorem choose_ranks (S : κ → V →ₗ[ℂ] X →ₗ[ℂ] Y) : Selectable (MaximalAt S) :=
  ⟨maximize_open S,fun m _ c e => MaximalAt.along m c e⟩

theorem Point.select_chart {ι τ ν : Type} [Fintype ι] [Finite τ] [Finite ν]
    {F : Square ℂ ι} {B N : LabelRead} {x y : V} (p : Point F B N x y)
    (L : τ → Submodule ℂ V) (H : ν → Submodule ℂ V)
    {S T : V → Prop} (lS : Selectable S) (lT : Selectable T) :
    ∃ u v, Point F B N u v ∧ Outside L u ∧ Outside H v ∧ S u ∧ T v := by
  obtain ⟨x₀,y₀,p₀,l₀,r₀⟩ := p.two_sided L H
  let P := fun u v => Point F B N u v ∧ Outside L u ∧ Outside H v
  have stepY (v : V) (q : ∃ u, P u v) (w : V) :
      ∀ᶠ t in 𝓝 (0 : ℂ), ∃ u, P u (step v w t) := by
    obtain ⟨u,g,l,r⟩ := q
    obtain ⟨d,e,c,fr⟩ := g.toChart.frame
    let a := Incidence.lift B N u d e w
    obtain ⟨ha,hn⟩ := lift_eq fr w
    have cu := cont_path B N u v d e a w
    have hu := path_zero fr a w
    have cv := cont_step v w
    have hv := step_zero v w
    filter_upwards [g.along cu cv hu hv (fun t => (stays fr ha hn t).1)
      (fun t => (stays fr ha hn t).2),l.along cu hu,r.along cv hv] with _ t i j
    exact ⟨_,t.1,i,j⟩

  obtain ⟨b,⟨a,g⟩,m⟩ := lT.choose _ ⟨_,_,p₀,l₀,r₀⟩ stepY
  have stepX (i : V) (q : ∃ j, P i j ∧ T j) (w : V) :
      ∀ᶠ t in 𝓝 (0 : ℂ), ∃ j, P (step i w t) j ∧ T j := by
    obtain ⟨j,⟨k,l,r⟩,o⟩ := q
    obtain ⟨d,e,c,fr⟩ := k.toChart.flip.frame
    let z := Incidence.lift (B.comp trMat) (N.comp trMat) j d e w
    obtain ⟨ha,hn⟩ := lift_eq fr w
    have cv := cont_path (B.comp trMat) (N.comp trMat) j i d e z w
    have hv := path_zero fr z w
    have cu := cont_step i w
    have hu := step_zero i w
    have stay := k.along cu cv hu hv
      (fun t => by simpa only [LinearMap.comp_apply,tr_outer] using (stays fr ha hn t).1)
      (fun t => by simpa only [LinearMap.comp_apply,tr_outer] using (stays fr ha hn t).2)
    filter_upwards [stay,l.along cu hu,r.along cv hv,lT.along o cv hv] with _ t i j u
    exact ⟨_,⟨t.1,i,j⟩,u⟩
  obtain ⟨u,⟨v,⟨p',l,r⟩,h⟩,w⟩ := lS.choose _ ⟨a,b,g,m⟩ stepX
  exact ⟨u,v,p',l,r,w,h⟩

end Rank41.Pencil

#print axioms Rank41.Pencil.Point.select_chart
