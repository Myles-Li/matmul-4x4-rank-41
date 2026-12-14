import VaryRank

/-! # Keeping the support of a first-order lift -/

noncomputable section
namespace Rank41.Motion
open Module Matrix Rank41.Incidence

open Filter

variable {X Y : Type} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    [AddCommGroup Y] [Module ℂ Y]

variable {P : V → Prop}

def General (P : V → Prop) := (∃ b, P b) ∧
  ∀ b, P b → ∀ z, ∀ᶠ t : ℂ in cofinite, P (z - t • b)

theorem proper (S : Submodule ℂ V) (ne : S ≠ ⊤) : General (fun b => b ∉ S) := by
  constructor
  · by_contra! h
    exact ne (top_unique fun x _ => h x)
  intro b hb z
  by_cases ex : ∃ t : ℂ, z - t • b ∈ S
  · obtain ⟨t,ht⟩ := ex
    filter_upwards [eventually_cofinite_ne t] with u nu
    intro hu
    have a := S.sub_mem ht hu
    rw [sub_sub_sub_cancel_left,← sub_smul,Submodule.smul_mem_iff _ (sub_ne_zero.mpr nu)] at a
    exact hb a
  · exact Eventually.of_forall fun t h => ex ⟨t,h⟩

theorem General.avoid {ι : Type} [Finite ι] (p : General P) (H : ι → Submodule ℂ V)
    (ne : ∀ i, H i ≠ ⊤) : General (fun b => P b ∧ ∀ i, b ∉ H i) := by
  obtain ⟨b,hb⟩ := p.1
  obtain ⟨c,hc⟩ := Submodule.exists_forall_notMem_of_forall_ne_top H ne
  have a : ∀ᶠ t : ℂ in cofinite, ∀ i, c - t • b ∉ H i := by
    apply eventually_all.mpr
    intro i
    by_cases h : b ∈ H i
    · exact Eventually.of_forall fun t g =>
        hc i (by simpa using (H i).add_mem g ((H i).smul_mem t h))
    · exact (proper _ (ne i)).2 _ h c
  obtain ⟨t,u,v⟩ := ((p.2 _ hb c).and a).exists
  exact ⟨⟨_,u,v⟩,fun _ h z => (p.2 _ h.1 z).and
    (eventually_all.mpr fun i => (proper _ (ne i)).2 _ (h.2 i) z)⟩

theorem general_all : General (fun _ => True) :=
  ⟨⟨0,trivial⟩,fun _ _ _ => Eventually.of_forall fun _ => trivial⟩

theorem peak {ι : Type} [Finite ι] (p : General P)
    (A : V →ₗ[ℂ] X →ₗ[ℂ] Y) (S : ι → Submodule ℂ X) :
    ∃ b, P b ∧ ∀ i, ∀ u ∈ S i, A b u = 0 → ∀ c, ∃ v ∈ S i, A b v = A c u := by
  classical
  let m := finrank ℂ X
  let val (b : V) (i : ι) : Fin (m+1) := ⟨rk ((A b).domRestrict (S i)),
    Nat.lt_succ_of_le (((A b).domRestrict (S i)).finrank_range_le.trans (S i).finrank_le)⟩
  obtain ⟨w,hw⟩ := p.1
  let D := val '' {w | P w}
  have ne : D.Nonempty := ⟨_,w,hw,rfl⟩
  obtain ⟨_,⟨b,hb,rfl⟩,max⟩ := Set.Finite.exists_maximal (Set.toFinite D) ne
  refine ⟨b,hb,?_⟩
  intro i u hu e c
  let f (x : V) (j : ι) := (A x).domRestrict (S j)
  have eq (t : ℂ) (j : ι) : f (c-t • b) j = f c j - t • f b j := by
    rw [show f (c-t • b) j = (A _).domRestrict _ from rfl,map_sub,map_smul]
    rfl
  have a : ∀ᶠ t : ℂ in cofinite, val b ≤ val (c-t • b) := by
    simp only [Pi.le_def]
    apply eventually_all.mpr
    intro j
    filter_upwards [keep_rank (f b j) (f c j)] with t ht
    change rk (f b j) ≤ rk (f (c-t • b) j)
    rwa [eq]
  have peakRank : ∀ᶠ t : ℂ in cofinite, rk (f c i - t • f b i) ≤ rk (f b i) := by
    filter_upwards [p.2 b hb c,a] with t ht ha
    rw [← eq]
    exact max ⟨_,ht,rfl⟩ ha i
  obtain ⟨v,q⟩ := vary_kernel (f b i) (f c i) peakRank (x := ⟨u,hu⟩) e
  exact ⟨v.val,v.property,q⟩

end Rank41.Motion

#print axioms Rank41.Motion.peak
#print axioms Rank41.Motion.General.avoid
