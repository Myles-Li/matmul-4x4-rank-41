import PolesOne
import ExtnGeneric

/-! # Choosing a common column on a general line of planes -/

noncomputable section
namespace Rank41.Poles
open Module Matrix Rank41.Incidence Radial Motion Extn
variable {n : ℕ} {r : Radial n}


open Filter Pencil Restriction

theorem rank_general {X Y ι : Type} [AddCommGroup X] [Module ℂ X]
    [FiniteDimensional ℂ X] [AddCommGroup Y] [Module ℂ Y] [Finite ι]
    (A : ι → V →ₗ[ℂ] X →ₗ[ℂ] Y) :
    General (fun z => ∀ i v, rk (A i v) ≤ rk (A i z)) := by
  constructor
  · let d (z : V) (i : ι) : Fin (finrank ℂ X + 1) :=
      ⟨_,Nat.lt_succ_of_le (A i z).finrank_range_le⟩
    obtain ⟨_,⟨z,rfl⟩,m⟩ := Set.Finite.exists_maximal (Set.toFinite (Set.range d))
      ⟨_,0,rfl⟩
    refine ⟨z,?_⟩
    intro i v
    have u : ∀ᶠ t : ℂ in cofinite, d z ≤ d (v-t • z) := by
      apply eventually_all.mpr
      intro j
      filter_upwards [keep_rank (A j z) (A j v)] with t ht
      change rk (A j z) ≤ rk (A j (v-t • z))
      rwa [map_sub,map_smul]
    have h := (inv_injective (G := ℂ)).tendsto_cofinite.eventually (keep_rank (A i v) (A i z))
    obtain ⟨t,mt,nt,g⟩ := (u.and ((eventually_cofinite_ne 0).and h)).exists
    apply g.trans
    apply le_trans _ (show rk (A i (v-t • z)) ≤ rk (A i z) from m ⟨_,rfl⟩ mt i)
    have e : A i z - t⁻¹ • A i v = -t⁻¹ • A i (v-t • z) := by
      rw [map_sub,map_smul,neg_smul,smul_sub,inv_smul_smul₀ nt,neg_sub]
    rw [e]
    exact Submodule.finrank_mono (by
      rintro _ ⟨x,rfl⟩
      exact ⟨-t⁻¹ • x,map_smul _ _ _⟩)
  intro z h v
  apply eventually_all.mpr
  intro i
  filter_upwards [keep_rank (A i z) (A i v)] with t ht
  intro w
  rw [map_sub,map_smul]
  exact (h i w).trans ht

theorem through {D : Submodule ℂ V} (d : 2 ≤ finrank ℂ D)
    {z : V} (hz : z ∈ D) (nz : z ≠ 0) :
    ∃ L : V →ₗ[ℂ] V, (∀ y, L y ∈ D ⊓ perp y) ∧ ∃ y, L y = z := by
  obtain ⟨w,hw,nw⟩ := away d nz
  obtain ⟨_,b,t⟩ := tests nz nw
  let L := (dotLeft w).smulRight z - (dotLeft z).smulRight w
  have f (y : V) : L y = (w ⬝ᵥ y) • z - (z ⬝ᵥ y) • w := rfl
  refine ⟨L,fun y => ⟨D.sub_mem (D.smul_mem _ hz) (D.smul_mem _ hw),?_⟩,b,?_⟩
  · change y ⬝ᵥ L y = 0
    rw [f,dotProduct_sub,dotProduct_smul,dotProduct_smul,dotProduct_comm y z,
      dotProduct_comm y w,smul_eq_mul,smul_eq_mul,mul_comm,sub_self]
  rw [f,dotProduct_comm w b,dotProduct_comm z b,t.ae,t.ne,one_smul,zero_smul,sub_zero]

end Rank41.Poles

#print axioms Rank41.Poles.through
#print axioms Rank41.Poles.rank_general

