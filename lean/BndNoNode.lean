import SelectedChart

/-! # Pure tests cannot be supported on a single moving node -/

noncomputable section
namespace Rank41.Radial
open Module Matrix Rank41.Incidence Restriction Pencil

variable {r s : Radial 40}

theorem Selected.large_rows {r : Radial 40} (o : r.Selected) (full : r.BroadColumns)
    (h : finrank ℂ r.H = 4) : finrank ℂ r.E ≤ 5 := by
  have d := o.limits
  have a := d.de
  have b := d.pv
  have c := d.dj
  by_contra! bad
  have := d.narrow (by omega) full
  omega

namespace Bnd

theorem small_family {T : Submodule ℂ Mat4} {D : Submodule ℂ V}
    (dd : finrank ℂ D = 2) (small : finrank ℂ T ≤ 2)
    (all : ∀ x ∈ D, 1 ≤ finrank ℂ (fiber T x)) :
    ∃ u : V, u ≠ 0 ∧ ∀ x ∈ D, vecMulVec x u ∈ T := by
  have get (x : V) (hx : x ∈ D) : ∃ v : V, v ≠ 0 ∧ vecMulVec x v ∈ T := by
    obtain ⟨v,hv,nv⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (show fiber T x ≠ ⊥ from fun e => by
        have d := all x hx
        rw [e,finrank_bot] at d
        contradiction)
    exact ⟨v,nv,hv⟩
  obtain ⟨z,hz,nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show D ≠ ⊥ from fun e => by rw [e,finrank_bot] at dd; contradiction)
  obtain ⟨w,hw,nw⟩ := away dd.ge nz
  obtain ⟨u,nu,tu⟩ := get z hz
  obtain ⟨v,nv,tv⟩ := get w hw
  obtain ⟨l,nl,tl⟩ := get (z+w) (D.add_mem hz hw)
  obtain ⟨x,y,p⟩ := tests nz nw
  let L := ((rowOuter z).comp ((LinearMap.id : End ℂ ℂ).smulRight u)).coprod
    ((rowOuter w).comp ((LinearMap.id : End ℂ ℂ).smulRight v))
  have act (a b : ℂ) : L (a,b) = vecMulVec z (a • u) + vecMulVec w (b • v) := rfl
  have inj : Function.Injective L := by
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨a,b⟩ h
    rw [act] at h
    have e := congrArg (vecMul x) h
    have f := congrArg (vecMul y) h
    simp only [vecMul_add,vecMul_vecMulVec,p.ad,p.nd,p.ae,p.ne,one_smul,zero_smul,
      zero_add,add_zero,vecMul_zero] at e f
    exact Prod.ext ((smul_eq_zero.mp e).resolve_right nu) ((smul_eq_zero.mp f).resolve_right nv)
  have inc : LinearMap.range L ≤ T := by
    rintro _ ⟨⟨a,b⟩,rfl⟩
    rw [act,vecMulVec_smul,vecMulVec_smul]
    exact T.add_mem (T.smul_mem _ tu) (T.smul_mem _ tv)
  have e := Submodule.eq_of_le_of_finrank_le inc (by
    rw [LinearMap.finrank_range_of_inj inj,finrank_prod,finrank_self]
    exact small)
  obtain ⟨⟨d,f⟩,k⟩ := e.ge tl
  rw [act,add_vecMulVec] at k
  have left := congrArg (vecMul x) k
  have right := congrArg (vecMul y) k
  simp only [vecMul_add,vecMul_vecMulVec,p.ad,p.nd,p.ae,p.ne,one_smul,zero_smul,
    zero_add,add_zero] at left right
  have sub : ray z ⊔ ray w ≤ D := sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hz)
    ((Submodule.span_singleton_le_iff_mem _ _).mpr hw)
  have t := Submodule.finrank_lt_finrank_of_lt (show ray z < ray z ⊔ ray w from
    lt_of_le_of_ne le_sup_left (fun e => nw ((sup_eq_left.mp e.symm) (in_ray _))))
  rw [show finrank ℂ (ray z) = 1 from finrank_span_singleton nz] at t
  refine ⟨l,nl,?_⟩
  intro x hx
  rw [← Submodule.eq_of_le_of_finrank_le sub (by omega)] at hx
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨v₁,rfl⟩ := Submodule.mem_span_singleton.mp ha
  obtain ⟨v₂,rfl⟩ := Submodule.mem_span_singleton.mp hb
  rw [add_vecMulVec,smul_vecMulVec,smul_vecMulVec]
  apply T.add_mem
  · rw [← left,vecMulVec_smul]
    exact T.smul_mem _ (T.smul_mem _ tu)
  rw [← right,vecMulVec_smul]
  exact T.smul_mem _ (T.smul_mem _ tv)


theorem no_node (m : r.Mirror s) (a : r.Selected) (b : s.Selected)
    (full : r.BroadColumns) {z : perp s.y} {u : V} (nz : z.val ≠ 0) (nu : u ≠ 0)
    (c : ℂ) (test : vecMulVec z.val u ∈ r.nodes c) : False := by
  classical
  let I := r.groupAt c
  let j := Iᶜ
  let T := freeInputs s.F j
  let D := ground s.F j
  have same (C : Mat4) : C ∈ T ↔ C ∈ r.nodes c := by
    constructor
    · intro h i hi
      rw [← m.right]
      exact h i (Finset.mem_compl.mpr hi)
    intro h i hi
    rw [m.right]
    exact h i (Finset.mem_compl.mp hi)
  have tu : vecMulVec z.val u ∈ T := (same _).mpr test
  have hz : z.val ∈ D := outer_in_carrier nu tu
  have low : 1 ≤ finrank ℂ (fiber T z.val) := by
    have q : ray u ≤ fiber T z.val := (Submodule.span_singleton_le_iff_mem _ _).mpr tu
    exact (finrank_span_singleton nu).ge.trans (Submodule.finrank_mono q)
  obtain ⟨w,nw,hw⟩ := second_fiber b.reg j nz
  have hw' : w ∈ D := has_column (low.trans hw)
  obtain ⟨two,sub⟩ := two_carrier hz hw' nz (not_ray z.property nw)
  have high : 2 ≤ finrank ℂ D := two.ge.trans (Submodule.finrank_mono sub)
  have mov := r.moving_node a.smooth full c
  have sh : shadow r.F I ≤ ann D := by
    intro x hx
    apply ann_iff.mpr
    have sub : D ≤ perp x := by
      apply carrier_le
      intro C h v
      exact hitsY (hx _ ((same C).mp h)) v
    exact fun _ h => sub h
  have sh2 := mov.big r.correct
  have sh3 : 2 ≤ finrank ℂ (ann D) := sh2.trans (Submodule.finrank_mono sh)
  have da := ann_dim D
  have de : finrank ℂ D = 2 ∧ finrank ℂ (ann D) = 2 :=
    (show ∀ a b : ℕ, 2 ≤ a → 2 ≤ b → a+b = 4 → a=2 ∧ b=2 by intros; omega) _ _ high sh3 da
  have dd := de.1
  have cap : I.card ≤ 10 := mov.few r.correct (by decide)
    (le_antisymm ((Submodule.finrank_mono sh).trans de.2.le) sh2)
  obtain ⟨i,k,cost,_,eq,_⟩ := original_split s.correct (by simp) dd j
  change OriginalTable (finrank ℂ (isolated s.F (ground s.F j) j)) i at cost
  rw [iso_ground] at cost
  have jj : jᶜ = I := compl_compl I
  rw [jj] at eq
  have small : finrank ℂ T ≤ 2 := by
    by_contra! bad
    have := cost.1.1 bad
    omega
  have sm := ground_small D hz nz z.property hw' nw dd
  have all := b.generic.full j high (m := 1) (by
    intro v hv
    obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp (sm hv)
    refine low.trans (Submodule.finrank_mono ?_)
    intro v hv
    rw [mem_fiber,smul_vecMulVec]
    exact T.smul_mem _ hv)
  obtain ⟨l,nl,lt⟩ := small_family dd small all
  exact r.thin_nodes a.smooth a.ordinary (by decide) a.two (Or.inl full) c D dd l nl
    (fun _ hx => (same _).mp (lt _ hx))

end Bnd
end Rank41.Radial

#print axioms Rank41.Radial.Selected.large_rows
#print axioms Rank41.Radial.Bnd.no_node
