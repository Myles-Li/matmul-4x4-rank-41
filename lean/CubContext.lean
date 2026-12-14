import CubFixed
import CubHyperplane
import OneSurface

/-! # Working on one whole line of singular columns -/

noncomputable section
namespace Rank41.Cub
open Module Matrix Rank41.Incidence
open CoefficientRankSum RectangularCompletion Restriction Pencil
open scoped Classical

open Extn Filter

structure Context (r : Radial 40) : Prop where
  rich : r.Rich
  sel : Generic r.F r.y
  dim : finrank ℂ r.simult = 16
  entries : finrank ℂ r.E = 3
  count : finrank ℂ r.pairSpace = 6

variable {r : Radial 40} {D : Submodule ℂ V} {z w : perp r.y}

theorem Context.cover (h : Context r) :
    ∃ S : Set (Submodule ℂ V), S.Finite ∧ (∀ L ∈ S, finrank ℂ L ≤ 2) ∧
      ∀ z : perp r.y, z ≠ 0 → ∀ u ∈ r.slots z, u ≠ 0 → ground r.F (r.missing z u) = ⊤ →
        ∃ L ∈ S, z.val ∈ L ∧ (∀ b ∈ Restriction.ann L, ∀ a,
          send r.F (r.surface b a) (vecMulVec z.val u) ∈ r.realWords) :=
  r.one_surfaces h.rich h.dim (by rw [h.entries,h.count]) (h.rich.noCross h.sel h.dim)

structure RegularOn (r : Radial 40) (P : r.Projection) (D : Submodule ℂ V) (z : perp r.y) : Prop where
  fixed_injective : Function.Injective (fixed P D z)
  proper : ∀ x : r.E, x ≠ 0 → r.cut z x = 0 → ground r.F (r.missing z x.val.1) ≠ ⊤
  ground_le : ∀ s, z.val ∈ ground r.F s → D ≤ ground r.F s
  minimum : ∀ s, ∀ v ∈ D, finrank ℂ (fiber (freeInputs r.F s) z.val) ≤
      finrank ℂ (fiber (freeInputs r.F s) v)

theorem Along.regular (p : Along (r := r) D z w) (h : Context r) (P : r.Projection) :
    ∀ᶠ t : ℂ in cofinite, RegularOn r P D (z+t • w) := by
  obtain ⟨S,fin,dim,cover⟩ := h.cover
  let : Finite ↥S := fin
  have k : ∀ᶠ t : ℂ in cofinite, ∀ L : S, (z+t • w).val ∈ L.val → D ≤ L.val :=
    eventually_all.mpr (fun L => p.general L.val)
  have a : ∀ᶠ t : ℂ in cofinite, ∀ s, (z+t • w).val ∈ ground r.F s → D ≤ ground r.F s :=
    eventually_all.mpr (fun s => p.general _)
  have b : ∀ᶠ t : ℂ in cofinite, ∀ s, ∀ v ∈ D,
      finrank ℂ (fiber (freeInputs r.F s) (z+t • w).val) ≤
      finrank ℂ (fiber (freeInputs r.F s) v) := eventually_all.mpr p.fibers
  filter_upwards [p.fixed_general h.rich P,k,a,b] with t j m l u
  refine ⟨j,?_,l,u⟩
  intro x nx cut full
  have nz : z+t • w ≠ 0 := fun e => (p.points t).nz (congrArg Subtype.val e)
  have s := r.slotmem.mpr ⟨_,r.cut_zero cut⟩
  obtain ⟨L,hL,zL,f⟩ := cover _ nz _ s (r.first_ne nz nx cut) full
  have e : D = L := Submodule.eq_of_le_of_finrank_le (m ⟨L,hL⟩ zL) ((dim L hL).trans p.dim.ge)
  obtain ⟨v,hv,a,b⟩ := fixed_nonzero h.rich.strong.cov P j (p.points t).ends.1 nx cut
  exact b (f _ (e ▸ hv) _)

theorem Along.off (p : Along (r := r) D z w) : D ≤ perp r.y := by
  rw [p.eq]
  exact sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr z.property)
    ((Submodule.span_singleton_le_iff_mem _ _).mpr w.property)

theorem Along.nz' (p : Along (r := r) D z w) : z ≠ 0 :=
  fun e => p.nz (congrArg Subtype.val e)

theorem Along.nw' (p : Along (r := r) D z w) : w ∉ Submodule.span ℂ {z} := by
  intro k
  obtain ⟨t,e⟩ := Submodule.mem_span_singleton.mp k
  exact p.nw (Submodule.mem_span_singleton.mpr ⟨t,congrArg Subtype.val e⟩)

theorem Along.moving (p : Along (r := r) D z w) (h : Context r) {P : r.Projection}
    (o : RegularOn r P D z) {x : r.E} (nx : x ≠ 0) (c : r.cut z x = 0) :
    ∃ a : r.Γ z x.val.1, r.firstOf z x.val.1 a *ᵥ w.val ≠ 0 := by
  obtain ⟨b,m,a,k⟩ := fixed_nonzero h.rich.strong.cov P o.fixed_injective p.ends.1 nx c
  by_contra! bad
  have l : LinearMap.range (r.firstOf z x.val.1) ≤ r.flat z w := by
    rintro _ ⟨u,rfl⟩
    exact ⟨u.val.1.property,bad u⟩
  have eq := Submodule.eq_of_le_of_finrank_le l (by
    rw [LinearMap.finrank_range_of_inj (r.first_inj z x.val.1)]
    exact (r.flat_dim p.nz' p.nw').trans (r.graph_large h.rich.strong.cov h.dim.le (r.cut_zero c)))
  have t : r.surface b a ∈ r.flat z w := by
    refine ⟨(r.allowed_iff _).mpr ⟨?_,r.surface_off h.rich.strong.cov _ _⟩,?_⟩
    · rw [r.surface_at,ann_iff.mp m _ p.ends.1,zero_smul]
    change r.surface b a *ᵥ w.val = 0
    rw [r.surface_at,ann_iff.mp m _ p.ends.2,zero_smul]
  obtain ⟨u,e⟩ := eq.ge t
  exact k ⟨_,u.val.2.property,by rw [← e,r.word_eq]; rfl⟩

end Rank41.Cub

#print axioms Rank41.Cub.Along.regular
#print axioms Rank41.Cub.Along.moving
