import FiveMoves
import HighChart

/-! # Two flags cannot transmit along the same visible column -/

noncomputable section
namespace Rank41.Radial
open Module Matrix Rank41.Incidence
variable {n : ℕ} (r : Radial n)

open Restriction Pencil

open Filter Topology
open scoped Matrix.Norms.Elementwise


variable {r s u v : Radial n} {a b t : ℂ} {w z y : V}

theorem share_vector {T U D : Submodule ℂ (V × V)}
    (h : T ≤ D) (k : U ≤ D) (l : finrank ℂ D < finrank ℂ T + finrank ℂ U) :
    ∃ p ∈ T, p ∈ U ∧ p ≠ 0 := by
  have d := Submodule.finrank_sup_add_finrank_inf_eq T U
  have i := Submodule.finrank_mono (sup_le h k)
  obtain ⟨p,m,e⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show T ⊓ U ≠ ⊥ by intro j; rw [j,finrank_bot] at d; omega)
  exact ⟨_,m.1,m.2,e⟩

theorem no_joint_word (m : r.Mirror s) (j : u.Mirror v) (turn : s.Turn v t)
    (nt : t ≠ 0) (i : r.score w = -a) (iw : r.scoreN w = 1)
    (k : u.score z = -b) (kz : u.scoreN z = 1)
    (same : u.axis b ∈ ray (r.axis a)) (see : Sees s.F (r.axis a))
    {p : V × V} (f : p ∈ r.transmitting s (r.axis a) w) (pn : p ≠ 0)
    (u0 : shear t p ∈ u.transmitting v (r.axis a) z) : False := by
  have f' := m.make_side i iw (in_ray _) f
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp same
  have cn : c ≠ 0 := by intro h; rw [h,zero_smul] at hc; exact u.axis_ne b hc.symm
  have back : r.axis a ∈ ray (u.axis b) := Submodule.mem_span_singleton.mpr
    ⟨c⁻¹,by rw [← hc,inv_smul_smul₀ cn]⟩
  have f'' := (j.make_side k kz back u0).carried turn f.1 k kz back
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
  obtain ⟨p₁,q₁⟩ := f'.both f'' ny k kz same
  obtain ⟨p₂,_⟩ := f''.both f' ny' i iw (in_ray _)
  have lo := r.five_large m.sx m.sy (f''.same.symm.trans f'.same) sy iw
    (s.carriedTo (r.axis a) p.1) (s.carried_mem (w := p.1) rfl)
    (s.carried_mem (w := p.2) (s.rowPairAt_iff.mp f.1)) p₁ q₁ p₂
  have up := s.carried_bound see (s.first_component (r.axis_ne a) f.1 pn)
  exact (by decide : ¬ 5 ≤ 4) (lo.trans up)

theorem no_joint (m : r.Mirror s) (j : u.Mirror v) (turn : s.Turn v t)
    (nt : t ≠ 0) (i : r.score w = -a) (iw : r.scoreN w = 1)
    (k : u.score z = -b) (kz : u.scoreN z = 1)
    (same : u.axis b ∈ ray (r.axis a)) (see : Sees s.F (r.axis a))
    (d : 2 ≤ finrank ℂ (r.transmitting s (r.axis a) w))
    (e : 2 ≤ finrank ℂ (u.transmitting v (r.axis a) z)) : False := by
  have h : (u.transmitting v (r.axis a) z).map (shear (-t)) ≤ s.rowPairAt (r.axis a) :=
    (Submodule.map_mono (show u.transmitting v (r.axis a) z ≤ v.rowPairAt _ from inf_le_left)).trans
      (turn.reverse.row_map _)
  have q := s.row_pair_bound (r.axis_ne a)
  obtain ⟨p,f,g,pn⟩ := share_vector (show r.transmitting s (r.axis a) w ≤ s.rowPairAt _ from
    inf_le_left) h (by rw [dim_shear]; omega)
  have u0 : shear t p ∈ u.transmitting v (r.axis a) z := by
    obtain ⟨l,hl,rfl⟩ := g
    rwa [show shear t (shear (-t) l) = l by simp [shear_apply]]
  exact no_joint_word m j turn nt i iw k kz same see f pn u0

end Rank41.Radial

#print axioms Rank41.Radial.no_joint
