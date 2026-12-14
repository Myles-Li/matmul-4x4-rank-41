import ChartRanks

/-! # Generic ranks in a two-parameter affine family -/

noncomputable section
namespace Rank41.Pencil
open Module Matrix Rank41.Incidence

open Filter Topology


open Motion
variable {X Y ι : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [FiniteDimensional ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]

theorem affine_open (C : X →ₗ[ℂ] Y) (A : V →ₗ[ℂ] X →ₗ[ℂ] Y) (u : ℂ → V)
    (hu : Continuous u) {x : V} (e : u 0 = x) :
    ∀ᶠ t in 𝓝 (0 : ℂ), rk (C + A x) ≤ rk (C + A (u t)) := by
  let L : (X →ₗ[ℂ] Y) →ₗ[ℂ] (X →L[ℂ] Y) := LinearMap.toContinuousLinearMap.toLinearMap
  have h := isOpen_setOfPred_nat_le_rank (𝕜 := ℂ) (E := X) (F := Y) (rk (C + A x))
  have w : L (C + A (u 0)) ∈ {f : X →L[ℂ] Y | ↑(rk (C + A x)) ≤ (f : X →ₗ[ℂ] Y).rank} := by
    rw [e]
    change ↑(finrank ℂ (LinearMap.range (C + A x))) ≤ Module.rank ℂ (LinearMap.range (C + A x))
    rw [finrank_eq_rank]
  have cont : Continuous (fun t => L (C + A (u t))) := by
    simp only [map_add,← LinearMap.comp_apply]
    exact continuous_const.add ((L.comp A).continuous_of_finiteDimensional.comp hu)
  filter_upwards [cont.continuousAt (h.mem_nhds w)] with t ht
  change ↑(rk (C + A x)) ≤ Module.rank ℂ (LinearMap.range (C + A (u t))) at ht
  rw [← finrank_eq_rank] at ht
  exact_mod_cast ht

theorem affine_step (C : X →ₗ[ℂ] Y) (A : V →ₗ[ℂ] X →ₗ[ℂ] Y) (x u : V)
    (Q : V → Prop) (move : ∀ v, ∀ᶠ t in 𝓝 (0 : ℂ), Q (step x v t)) :
    ∃ y, Q y ∧ rk (C + A u) ≤ rk (C + A y) := by
  have cv : ContinuousAt (fun t : ℂ => t/(1-t)) 0 :=
    continuousAt_id.div (continuousAt_const.sub continuousAt_id) (by simp)
  have zero : Tendsto (fun t : ℂ => t/(1-t)) (𝓝 0) (𝓝 0) := by
    simpa using cv.tendsto
  have ne : ∀ᶠ t in 𝓝 (0 : ℂ), 1-t ≠ 0 :=
    (continuousAt_const.sub continuousAt_id).eventually_ne (by simp)
  have a := (keep_rank (C + A u) (C + A x)).filter_mono (nhdsNE_le_cofinite 0)
  obtain ⟨t,up,m,p⟩ := (a.and (eventually_nhdsWithin_of_eventually_nhds
    (ne.and (zero.eventually (move (x-u)))))).exists
  let y := step x (x-u) (t/(1-t))
  have e : C + A x - t • (C + A u) = (1-t) • (C + A y) := by
    rw [show y = step x (x-u) (t/(1-t)) from rfl,step,map_add,map_smul,map_sub,smul_add (1-t),smul_add (1-t),
      smul_smul,mul_div_cancel₀ _ m,sub_smul,sub_smul,one_smul,one_smul,smul_sub,smul_add]
    abel
  refine ⟨y,p,up.trans (Submodule.finrank_mono ?_)⟩
  rw [e]
  rintro _ ⟨z,rfl⟩
  exact ⟨(1-t) • z,map_smul _ _ _⟩

def PairPeak (K : ι → X →ₗ[ℂ] Y) (A B : ι → V →ₗ[ℂ] X →ₗ[ℂ] Y) (y : V) :=
  ∀ i, ∃ b, ∀ u v : V, rk (K i + A i u + B i v) ≤ rk (K i + A i y + B i b)

theorem finite_conditions [Finite ι] (P : ι → V → Prop) (h : ∀ i, Selectable (P i)) :
    Selectable (fun x => ∀ i, P i x) := by
  classical
  let _ := Fintype.ofFinite ι
  have a (s : Finset ι) : Selectable (fun x => ∀ i ∈ s, P i x) := by
    induction s using Finset.induction_on with
    | empty =>
      constructor
      · intro Q e _
        simpa using e
      · intro _ _ _ _ _
        simp
    | @insert i s _ ih =>
      simpa only [Finset.forall_mem_insert] using (h i).and ih
  simpa using a Finset.univ

theorem pair_peak [Finite ι] (K : ι → X →ₗ[ℂ] Y)
    (A B : ι → V →ₗ[ℂ] X →ₗ[ℂ] Y) : Selectable (PairPeak K A B) := by
  apply finite_conditions (fun i y => ∃ b, ∀ u v : V,
    rk (K i + A i u + B i v) ≤ rk (K i + A i y + B i b))
  intro i
  constructor
  · intro Q h p
    obtain ⟨x,hx⟩ := h
    let d (a : V × V) : Fin (finrank ℂ X + 1) :=
      ⟨_,Nat.lt_succ_of_le (K i + A i a.1 + B i a.2).finrank_range_le⟩
    obtain ⟨_,⟨⟨u,v⟩,rfl⟩,m⟩ := Set.Finite.exists_maximal (Set.toFinite (Set.range d))
      ⟨_,⟨(0,0),rfl⟩⟩
    obtain ⟨y,q,g⟩ := affine_step (K i + B i v) (A i) x u Q (p x hx)
    rw [add_right_comm,add_right_comm (K i) (B i v)] at g
    refine ⟨y,q,v,fun r s => le_trans ?_ g⟩
    exact le_of_not_gt fun bad => (not_le.mpr bad) (m ⟨(r,s),rfl⟩ bad.le)
  rintro x ⟨b,r⟩ u c e
  filter_upwards [affine_open (K i + B i b) (A i) u c e] with t l
  rw [add_right_comm,add_right_comm (K i) (B i b)] at l
  exact ⟨b,fun s v => (r s v).trans l⟩

end Rank41.Pencil

#print axioms Rank41.Pencil.pair_peak
#print axioms Rank41.Pencil.finite_conditions
