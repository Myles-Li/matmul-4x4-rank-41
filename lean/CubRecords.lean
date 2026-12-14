import CubExchange

/-! # The exact support and the rank-one restriction on a line -/

noncomputable section
namespace Rank41.Cub
open Module Matrix Rank41.Incidence
open CoefficientRankSum RectangularCompletion Restriction Pencil
open scoped Classical

variable {r : Radial 40} {D : Submodule ℂ V} {z w : perp r.y} {x : r.E}

abbrev headMap (r : Radial 40) (z w : perp r.y) (x : r.E) :=
  (atCol w.val).comp (r.firstOf z x.val.1)

abbrev flatDomain (r : Radial 40) (z w : perp r.y) (x : r.E) :=
  LinearMap.ker (headMap r z w x)

abbrev flatActs (r : Radial 40) (z w : perp r.y) (x : r.E) :=
  (r.firstOf z x.val.1).domRestrict (flatDomain r z w x)

abbrev phiAll (P : r.Projection) (z : perp r.y) (x : r.E) :=
  P.π.comp (pack r.F (vecMulVec z.val x.val.1))

namespace At

variable (p : At r D z w x)
include p

theorem large_flat : 5 ≤ finrank ℂ (flatDomain r z w x) := by
  have a := r.graph_large p.ctx.rich.strong.cov p.ctx.dim.le (r.cut_zero p.cut)
  let : AddCommGroup (r.Γ z x.val.1) := Module.addCommMonoidToAddCommGroup ℂ
  have b := (headMap r z w x).finrank_range_add_finrank_ker
  have u : finrank ℂ (LinearMap.range (headMap r z w x)) ≤ 1 := p.first_rank
  unfold flatDomain
  omega

theorem full_block :
    finrank ℂ (opposite r.F (r.missing z x.val.1)) = 1 ∧
      freeInputs r.F (r.missing z x.val.1) = columnsIn (ground r.F (r.missing z x.val.1)) := by
  let m := r.secondOf z x.val.1
  let s := r.missing z x.val.1
  let T := freeInputs r.F s
  let : AddCommGroup (r.Γ z x.val.1) := Module.addCommMonoidToAddCommGroup ℂ
  have z0 := rk_restrict (headMap r z w x) m
  have u := ray_rank (m.domRestrict (flatDomain r z w x)) p.path.nz
    (fun a => r.missing_word _ _ (r.word_eq z x.val.1 a.val).symm)
    (fun a => p.flat_ray a.val a.property)
  have bound := z0.trans (Nat.add_le_add p.first_rank u)
  have m0 := opposite_bound (r.cut_zero p.cut) p.ctx.rich.strong.cov p.ctx.dim
  have a := m0.trans (Nat.add_le_add bound le_rfl)
  apply And.right (support_full r.correct (by simp) p.dim p.lo
    ((fiber T z.val).finrank_le.trans dimV.le) p.full ?_)
  exact (show ∀ i j : ℕ, 6 ≤ 1+i+j → 5 ≤ j+i by intros; omega) _ _ a

theorem flat_rank (P : r.Projection) :
    rk ((phiAll P z x).domRestrict (r.flat z w)) ≤ 1 := by
  let A := flatActs r z w x
  have inj : Function.Injective A := fun _ _ e => Subtype.ext (r.first_inj _ _ e)
  let L := (phiAll P z x).domRestrict (r.flat z w)
  have sub : LinearMap.range A ≤ (LinearMap.ker L).map (r.flat z w).subtype := by
    rintro _ ⟨a,rfl⟩
    refine ⟨⟨_,a.val.val.1.property,a.property⟩,?_,rfl⟩
    apply LinearMap.mem_ker.mpr
    change P.π (send r.F (r.firstOf z x.val.1 a.val) (vecMulVec z.val x.val.1)) = 0
    exact (P.detects _ (r.feed_sim (r.cut_zero p.cut) a.val.val.1)).mpr
      ⟨_,a.val.val.2.property,(r.word_eq z x.val.1 a.val).symm⟩
  have b := Submodule.finrank_mono sub
  rw [LinearMap.finrank_range_of_inj inj,Submodule.finrank_map_subtype_eq] at b
  have low : 5 ≤ finrank ℂ (LinearMap.ker L) := p.large_flat.trans b
  have v := L.finrank_range_add_finrank_ker
  have d := r.flat_dim p.path.nz' p.path.nw'
  change finrank ℂ (LinearMap.range L) ≤ 1
  omega

theorem slice_rank (P : r.Projection) {b : V} (hb : b ∈ ann D) :
    rk (family P z x b) ≤ 1 := by
  refine le_trans (Submodule.finrank_mono ?_) (p.flat_rank P)
  rintro _ ⟨a,rfl⟩
  have h : r.surface b a ∈ r.flat z w := by
    refine ⟨(r.allowed_iff _).mpr ⟨?_,r.surface_off p.ctx.rich.strong.cov _ _⟩,?_⟩
    · rw [r.surface_at,ann_iff.mp hb _ p.path.ends.1,zero_smul]
    change r.surface b a *ᵥ w.val = 0
    rw [r.surface_at,ann_iff.mp hb _ p.path.ends.2,zero_smul]
  exact ⟨⟨_,h⟩,rfl⟩

theorem anchor :
    ∃ a h : V, a ≠ 0 ∧ h ≠ 0 ∧
      ground r.F (r.missing z x.val.1) = perp h ∧
      ∀ i ∉ r.missing z x.val.1, r.F.left i (vecMulVec a h) = 0 := by
  let s := r.missing z x.val.1
  let T := ground r.F s
  have d : finrank ℂ T = 3 := p.dim
  have e := ann_dim T
  rw [d] at e
  obtain ⟨h,m,n⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show ann T ≠ ⊥ from fun u => by rw [u,finrank_bot] at e; omega)
  have eq : T = perp h := Submodule.eq_of_le_of_finrank_le (fun _ l => ann_iff.mp m _ l)
    ((perp_dim n).le.trans d.ge)
  have k : finrank ℂ (other r.F T s) = 1 := p.full_block.1
  rw [eq,directions_dim r.F s n] at k
  obtain ⟨a,t,j⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show directions r.F s h ≠ ⊥ from fun b => by rw [b,finrank_bot] at k; contradiction)
  exact ⟨a,h,j,n,eq,t⟩

end At
end Rank41.Cub

#print axioms Rank41.Cub.At.full_block
#print axioms Rank41.Cub.At.slice_rank
#print axioms Rank41.Cub.At.anchor
