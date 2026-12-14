import CubContext

/-! # Exchange on the line of a fixed support -/

noncomputable section
namespace Rank41.Cub
open Module Matrix Rank41.Incidence
open CoefficientRankSum RectangularCompletion Restriction Pencil
open scoped Classical

variable {r : Radial 40} {D : Submodule ℂ V} {z w : perp r.y} {x : r.E}

structure At (r : Radial 40) (D : Submodule ℂ V) (z w : perp r.y) (x : r.E) : Prop where
  ctx : Context r
  path : Along (r := r) D z w
  nx : x ≠ 0
  cut : r.cut z x = 0
  move : ∃ a : r.Γ z x.val.1, r.firstOf z x.val.1 a *ᵥ w.val ≠ 0
  section_eq : ground r.F (r.missing z x.val.1) ⊓ perp r.y = D
  dim : finrank ℂ (ground r.F (r.missing z x.val.1)) = 3
  full : ∀ t ∈ ground r.F (r.missing z x.val.1),
    finrank ℂ (fiber (freeInputs r.F (r.missing z x.val.1)) z.val) ≤
      finrank ℂ (fiber (freeInputs r.F (r.missing z x.val.1)) t)

theorem At.make (p : Along (r := r) D z w) (h : Context r) {P : r.Projection}
    (o : RegularOn r P D z) (nx : x ≠ 0) (c : r.cut z x = 0) : At r D z w x := by
  let s := r.missing z x.val.1
  let H := ground r.F s
  have lo := r.two_in_fiber p.nz' (r.first_ne p.nz' nx c) (r.cut_zero c)
  obtain ⟨v,nv,q⟩ := second_fiber h.rich.reg s p.nz
  have hz := has_column ((by decide : 0 < 2).trans_le lo)
  have hv := has_column ((by decide : 0 < 2).trans_le (lo.trans q))
  have lt : H ⊓ perp r.y < H := lt_of_le_of_ne inf_le_left (fun e =>
    nv (show v ∈ H ⊓ perp r.y from e.ge hv).2)
  have l : D ≤ H ⊓ perp r.y := le_inf (o.ground_le s hz) p.off
  have a := Submodule.finrank_lt_finrank_of_lt lt
  have b := Submodule.finrank_mono l
  have d := Submodule.finrank_lt_finrank_of_lt (show H < ⊤ from
    lt_top_iff_ne_top.mpr (o.proper x nx c))
  rw [finrank_top,dimV] at d
  rw [p.dim] at b
  have j := lt_of_lt_of_le a (Nat.le_of_lt_succ d)
  have eq : H ⊓ perp r.y = D := (Submodule.eq_of_le_of_finrank_le l
    ((Nat.le_of_lt_succ j).trans p.dim.ge)).symm
  have k : finrank ℂ H = 3 := le_antisymm (Nat.le_of_lt_succ d) (lt_of_le_of_lt b a)
  exact ⟨h,p,nx,c,p.moving h o nx c,eq,k,h.sel.full s ((by decide : 2 ≤ 3).trans k.ge)
    (fun t ht => o.minimum s _ (eq.le ht))⟩

namespace At

variable (p : At r D z w x)
include p

theorem lo : 2 ≤ finrank ℂ (fiber (freeInputs r.F (r.missing z x.val.1)) z.val) :=
  r.two_in_fiber p.path.nz' (r.first_ne p.path.nz' p.nx p.cut) (r.cut_zero p.cut)

theorem second_plane (a : r.Γ z x.val.1) (u : V) :
    r.secondOf z x.val.1 a *ᵥ u ∈ D := by
  have k := r.missing_word _ _ (r.word_eq z x.val.1 a).symm
  exact p.section_eq.le ⟨all_columns _ k u,hitsY a.val.2.property u⟩

theorem coordinates {t : V} (ht : t ∈ D) : ∃ a b : ℂ, t = a • z.val + b • w.val := by
  rw [p.path.eq] at ht
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp ht
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hu
  obtain ⟨b,rfl⟩ := Submodule.mem_span_singleton.mp hv
  exact ⟨a,b,rfl⟩

omit p in
theorem exchange (a b : r.Γ z x.val.1) (u : V) :
    r.firstOf z x.val.1 a *ᵥ r.secondOf z x.val.1 b *ᵥ u =
    r.firstOf z x.val.1 b *ᵥ r.secondOf z x.val.1 a *ᵥ u := by
  rw [mulVec_mulVec,mulVec_mulVec,r.crosses]

theorem flat_ray (b : r.Γ z x.val.1) (bw : r.firstOf z x.val.1 b *ᵥ w.val = 0)
    (u : V) : r.secondOf z x.val.1 b *ᵥ u ∈ ray z.val := by
  obtain ⟨a,ma⟩ := p.move
  obtain ⟨s,t,l⟩ := p.coordinates (p.second_plane b u)
  obtain ⟨i,j,m⟩ := p.coordinates (p.second_plane a u)
  have h := exchange a b u
  have za : r.firstOf z x.val.1 a *ᵥ z.val = 0 := Radial.kill_z a.val.1
  have zb : r.firstOf z x.val.1 b *ᵥ z.val = 0 := Radial.kill_z b.val.1
  rw [l,m,mulVec_add,mulVec_add,mulVec_smul,mulVec_smul,mulVec_smul,mulVec_smul,
    za,zb,bw,smul_zero,smul_zero,smul_zero,zero_add,zero_add] at h
  rw [l,(smul_eq_zero.mp h).resolve_right ma,zero_smul,add_zero]
  exact Submodule.mem_span_singleton.mpr ⟨_,rfl⟩

theorem support_count :
    finrank ℂ (fiber (freeInputs r.F (r.missing z x.val.1)) z.val) +
      finrank ℂ (opposite r.F (r.missing z x.val.1)) ≤ 5 := by
  by_contra! bad
  let s := r.missing z x.val.1
  let e := finrank ℂ (fiber (freeInputs r.F s) z.val)
  have hi : e ≤ 4 := (fiber _ _).finrank_le.trans dimV.le
  have b := support_full r.correct (by simp) p.dim p.lo hi p.full
    (by rw [Nat.add_comm]; exact (by decide : 5 ≤ 6).trans bad)
  have k := b.1
  have t := b.2.1
  omega

theorem outside : ∃ (a : r.Γ z x.val.1) (u : V), r.secondOf z x.val.1 a *ᵥ u ∉ ray z.val := by
  by_contra! bad
  let : AddCommGroup (r.Γ z x.val.1) := Module.addCommMonoidToAddCommGroup ℂ
  have q := ray_rank (r.secondOf z x.val.1) p.path.nz
    (fun a => r.missing_word _ _ (r.word_eq z x.val.1 a).symm) bad
  have l := opposite_bound (r.cut_zero p.cut) p.ctx.rich.strong.cov p.ctx.dim
  have t := (l.trans (Nat.add_le_add q le_rfl)).trans p.support_count
  contradiction

theorem first_rank :
    finrank ℂ (LinearMap.range ((atCol w.val).comp (r.firstOf z x.val.1))) ≤ 1 := by
  obtain ⟨a,u,k⟩ := p.outside
  obtain ⟨s,t,l⟩ := p.coordinates (p.second_plane a u)
  have nt : t ≠ 0 := by
    intro e
    rw [l,e,zero_smul,add_zero] at k
    exact k (Submodule.mem_span_singleton.mpr ⟨_,rfl⟩)
  refine le_trans (Submodule.finrank_mono ?_) (dim_ray (r.firstOf z x.val.1 a *ᵥ w.val))
  rintro _ ⟨b,rfl⟩
  obtain ⟨i,j,m⟩ := p.coordinates (p.second_plane b u)
  have h := exchange b a u
  have za : r.firstOf z x.val.1 a *ᵥ z.val = 0 := Radial.kill_z a.val.1
  have zb : r.firstOf z x.val.1 b *ᵥ z.val = 0 := Radial.kill_z b.val.1
  rw [l,m,mulVec_add,mulVec_add,mulVec_smul,mulVec_smul,mulVec_smul,mulVec_smul,
    za,zb,smul_zero,smul_zero,zero_add,zero_add] at h
  exact ((ray _).smul_mem_iff nt).mp (Submodule.mem_span_singleton.mpr ⟨j,h.symm⟩)

end At
end Rank41.Cub

#print axioms Rank41.Cub.At.make
#print axioms Rank41.Cub.At.first_rank
