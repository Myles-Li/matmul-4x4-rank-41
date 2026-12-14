import RadialColumn

/-! # Excluding two common five-dimensional spaces -/

noncomputable section
namespace Rank41.Radial
open Module Matrix Rank41.Incidence
variable {n : ℕ} (r : Radial n)

open Restriction Pencil

open Filter Topology
open scoped Matrix.Norms.Elementwise


variable {r s u v : Radial n} {a b t : ℂ} {w z : V}

theorem no_double (m : r.Mirror s) (j : u.Mirror v) (turn : s.Turn v t)
    (nt : t ≠ 0) (i : r.score w = -a) (iw : r.scoreN w = 1)
    (k : u.score z = -b) (kz : u.scoreN z = 1)
    (same : u.axis b ∈ ray (r.axis a)) (back : r.axis a ∈ ray (u.axis b))
    (see : Sees s.F (r.axis a)) (eq : r.axisPlane = u.axisPlane)
    (h : r.Concentrated s) (l : u.Concentrated v)
    (a₀ : r.Seventeen) (b₀ : u.Seventeen) : False := by
  obtain ⟨p,f,pn⟩ := a₀.one m i iw
  obtain ⟨d,g,dn⟩ := b₀.one j k kz
  let q := shear (-t) d
  have g' := u.transmitting_multiple v back g
  have hq : q ∈ s.rowPairAt (r.axis a) := turn.reverse.row_map _ ⟨d,g'.1,rfl⟩
  have qd : shear t q = d := by simp [q,shear_apply]
  have eqx : u.x = r.x := (j.sy.symm.trans turn.y).trans m.sy
  have f₁ := m.make_side i iw (in_ray _) f
  have f₂ := l.carried j turn f.1 (eq.le (r.in_axes a))
  have g₁ := h.side m hq (r.in_axes a)
  have g₂ := (j.make_side (p := shear t q) k kz back (qd.symm ▸ g')).carried turn hq k kz back
  have sy : s.q u.y ≠ 0 := by
    rw [← j.sx,turn.x,step,map_add,map_smul,s.pure.qx,zero_add]
    exact smul_ne_zero nt s.pure.qp
  have ny : u.y ∉ ray r.y := by
    rintro l
    obtain ⟨t₀,l⟩ := Submodule.mem_span_singleton.mp l
    exact sy (by rw [← l,← m.sx,map_smul,s.pure.qx,smul_zero])
  have ny' : r.y ∉ ray u.y := by
    rintro l
    obtain ⟨t₀,l⟩ := Submodule.mem_span_singleton.mp l
    have nT : t₀ ≠ 0 := by intro e; rw [e,zero_smul] at l; exact r.g.toFrame.right_ne l.symm
    exact ny (Submodule.mem_span_singleton.mpr ⟨t₀⁻¹,by rw [← l,inv_smul_smul₀ nT]⟩)

  have A := f₁.radial_column f₂ ny eq i iw (in_ray _)
  have B := (f₂.both f₁ ny' i iw (in_ray _)).1
  have C := (g₁.both g₂ ny k kz same).1
  have D := g₂.radial_column g₁ ny' eq.symm k kz same
  have big := r.four_large m.sx m.sy eqx sy iw
    (s.carriedTo (r.axis a) p.1 ⊓ s.carriedTo (r.axis a) q.1)
    ⟨s.carried_mem (w := p.1) rfl,s.carried_mem (w := q.1) rfl⟩
    ⟨s.carried_mem (w := p.2) (s.rowPairAt_iff.mp f.1),s.carried_mem (w := q.2)
      (s.rowPairAt_iff.mp hq)⟩ ⟨A,C⟩ ⟨B,D⟩
  obtain ⟨c,ec⟩ := s.large_carried (r.axis_ne a) see f.1 hq pn big
  have zc : c ≠ 0 := by
    intro h
    rw [h,zero_smul] at ec
    exact dn (qd.symm.trans (by rw [ec,map_zero]))
  apply no_joint_word m j turn nt i iw k kz same see f pn
  apply ((u.transmitting v (r.axis a) z).smul_mem_iff zc).mp
  rwa [← map_smul,← ec,qd]

end Rank41.Radial

#print axioms Rank41.Radial.no_double
