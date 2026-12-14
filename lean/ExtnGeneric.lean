import ExtnFaithful
import MovingLimit

/-! # Simultaneous maximality on a general set of normals -/

noncomputable section
namespace Rank41.Extn
open Module Matrix Rank41.Incidence Radial Motion Pencil Filter
variable {n : ℕ} (r : Radial n)

variable {P : V → Prop}

theorem general_plus (p : General P) {b : V} (hb : P b) (a : V) :
    ∀ᶠ t : ℂ in cofinite, P (a+t • b) := by
  have t := (neg_injective (G := ℂ)).tendsto_cofinite.eventually (p.2 b hb a)
  simpa only [neg_smul,sub_neg_eq_add] using t

theorem peak_general {ι X Y : Type} [AddCommGroup X] [Module ℂ X]
    [FiniteDimensional ℂ X] [AddCommGroup Y] [Module ℂ Y] [Finite ι] (p : General P)
    (A : V →ₗ[ℂ] X →ₗ[ℂ] Y) (S : ι → Submodule ℂ X) :
    ∃ H : V → Prop, General H ∧ ∀ b, H b → P b ∧ ∀ i, ∀ u ∈ S i, A b u = 0 → ∀ c, ∃ v ∈ S i, A b v = A c u := by
  classical
  let m := finrank ℂ X
  let val (b : V) (i : ι) : Fin (m+1) := ⟨rk ((A b).domRestrict (S i)),
    Nat.lt_succ_of_le (((A b).domRestrict (S i)).finrank_range_le.trans (S i).finrank_le)⟩
  obtain ⟨w,hw⟩ := p.1
  let D := val '' {w | P w}
  have ne : D.Nonempty := ⟨_,w,hw,rfl⟩
  obtain ⟨_,⟨b₀,hb₀,rfl⟩,max⟩ := Set.Finite.exists_maximal (Set.toFinite D) ne
  let H := fun b => P b ∧ val b₀ ≤ val b
  let f (x : V) (j : ι) := (A x).domRestrict (S j)
  have eq (b c : V) (t : ℂ) (j : ι) : f (c-t • b) j = f c j - t • f b j := by
    rw [show f (c-t • b) j = (A _).domRestrict _ from rfl,map_sub,map_smul]
    rfl
  have a (b c : V) : ∀ᶠ t : ℂ in cofinite, val b ≤ val (c-t • b) := by
    simp only [Pi.le_def]
    apply eventually_all.mpr
    intro j
    filter_upwards [keep_rank (f b j) (f c j)] with t ht
    change rk (f b j) ≤ rk (f (c-t • b) j)
    rwa [eq]
  have gen : General H := by
    refine ⟨⟨b₀,hb₀,le_rfl⟩,?_⟩
    intro b h c
    exact (p.2 _ h.1 c).and ((a b c).mono fun _ ht => h.2.trans ht)
  refine ⟨H,gen,fun b hb => ⟨hb.1,?_⟩⟩
  intro i u hu e c
  have peakRank : ∀ᶠ t : ℂ in cofinite, rk (f c i - t • f b i) ≤ rk (f b i) := by
    filter_upwards [gen.2 b hb c] with t ht
    rw [← eq]
    exact (max ⟨_,ht.1,rfl⟩ ht.2 i).trans (hb.2 i)
  obtain ⟨v,q⟩ := vary_kernel (f b i) (f c i) peakRank (x := ⟨u,hu⟩) e
  exact ⟨v.val,v.property,q⟩

theorem normal_general (p : General P) :
    ∃ H : V → Prop, General H ∧ ∀ b, H b → P b ∧ r.Normal b := by
  classical
  let I := {s : Set (Fin n) // r.allBlind s ≠ ⊥}
  choose z hz nz using fun i : I => Submodule.exists_mem_ne_zero_of_ne_bot i.property
  let K : Option I → Submodule ℂ V
    | none => ray r.y
    | some i => perp (z i).val
  have a (i) : K i ≠ ⊤ := by
    have d : finrank ℂ (K i) ≤ 3 := by
      cases i with
      | none => exact (dim_ray _).trans (by decide)
      | some i => exact (perp_dim (show (z i).val ≠ 0 from fun e => nz i (Subtype.ext e))).le
    intro e
    rw [e,finrank_top,dimV] at d
    contradiction
  refine ⟨_,p.avoid K a,fun b h => ⟨h.1,free_row_iff.mpr (h.2 none),?_⟩⟩
  intro s hs
  refine ⟨_,hz ⟨s,hs⟩,?_⟩
  rw [dotProduct_comm]
  exact h.2 (some ⟨s,hs⟩)

theorem flowing (g : r.Covered) (p : General P) :
    ∃ H : V → Prop, General H ∧ ∀ b, H b → P b ∧ r.Normal b ∧ r.Fluid b := by
  obtain ⟨W,w,l⟩ := normal_general r p
  obtain ⟨H,h,k⟩ := peak_general w r.layerFamily r.supported
  refine ⟨H,h,?_⟩
  intro b hb
  obtain ⟨m,q⟩ := k b hb
  refine ⟨(l b m).1,(l b m).2,?_⟩
  intro B h c
  let s := {k | r.F.right k B.val = 0}
  obtain ⟨u,mu,e⟩ := q s B (fun _ a => a) h c
  refine ⟨-u,?_,?_⟩
  · intro k hk
    have z : r.F.right k u.val = 0 := mu k hk
    rw [Submodule.coe_neg,map_neg,z,neg_zero]
  · intro t
    apply (Submodule.Quotient.mk_eq_zero r.layer).mp
    change r.layer.mkQ (_ + _) = 0
    rw [map_add,shot_layerFamily _ g,map_neg,e,LinearMap.neg_apply,layerFamily_apply,neg_add_cancel]

end Rank41.Extn

#print axioms Rank41.Extn.peak_general
#print axioms Rank41.Extn.flowing
