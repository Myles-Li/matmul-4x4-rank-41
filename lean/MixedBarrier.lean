import AllLanes

/-! # A single visible mixed transfer needs at least seventeen dimensions -/

noncomputable section
namespace Rank41.Radial
open Module Matrix Rank41.Incidence
variable {n : ℕ} (r : Radial n)

open Restriction Pencil

open Filter Topology
open scoped Matrix.Norms.Elementwise


variable {r s : Radial n} {a : ℂ} {w : V}

theorem onTangent_allowed (m : r.Mirror s)
    (i : r.score w = -a) (j : r.scoreN w = 1) :
    trMat r.P ∈ s.allowed (r.across m a) ∧ trMat (r.dir w) ∈ s.allowed (r.across m a) := by
  obtain ⟨hx,hp,hw⟩ := r.on_axis_dots i j (in_ray _)
  have b : (r.across m a).val = r.axis a := rfl
  rw [allowed_iff,allowed_iff]
  exact ⟨⟨by rw [onTangent_P,onTangent,b,add_mulVec,outer_apply,outer_apply,hp,hx,
      zero_smul,zero_smul,add_zero],m.keep (r.g.pure_respects r.pure)⟩,
    by rw [onTangent_dir,onTangent,b,add_mulVec,outer_apply,outer_apply,hx,hw,
      zero_smul,zero_smul,add_zero],m.keep (r.dir_kept _)⟩

theorem no_tangent_small (m : r.Mirror s) (see : Sees s.F (r.axis a))
    (i : r.score w = -a) (j : r.scoreN w = 1) (d : finrank ℂ s.simult ≤ 16)
    {p : V × V} (mem : p ∈ r.transmitting s (r.axis a) w) (np : p ≠ 0) : False := by
  let z := r.across m a
  have nz : z ≠ 0 := fun t => r.axis_ne a (congrArg Subtype.val t)
  obtain ⟨x,nx,h⟩ := s.kernel_plane (z := z) (u := p.1) (v := p.2) m.back.cov d
    mem.1 nz (s.first_component (r.axis_ne a) mem.1 np) see
  have k := m.make_side i j (in_ray _) mem
  obtain ⟨c,r₁⟩ := k.left
  obtain ⟨e,r₂⟩ := k.right
  obtain ⟨A,B⟩ := onTangent_allowed m i j
  rw [onTangent_P] at A
  rw [onTangent_dir] at B
  have f := (h _ A).mp ⟨c,s.silent_lift r₁ k.killP,r₁⟩
  have g := (h _ B).mp ⟨e,s.silent_lift r₂ k.killW,r₂⟩
  have vx : r.x ⬝ᵥ x.val = 0 := by rw [← m.sy]; exact x.property
  rw [onTangent,add_mulVec,outer_apply,outer_apply,vx,zero_smul,add_zero] at f g
  have pz := (smul_eq_zero.mp f).resolve_right r.g.toFrame.right_ne
  have az := (smul_eq_zero.mp g).resolve_right r.g.toFrame.right_ne
  let C := vecMulVec x.val r.y
  have l : vecMul r.x C = 0 := by rw [show C = vecMulVec _ _ from rfl,vecMul_vecMulVec,vx,zero_smul]
  have q : vecMul r.p C = 0 := by rw [show C = vecMulVec _ _ from rfl,vecMul_vecMulVec,pz,zero_smul]
  have v : vecMul (r.move w) C = 0 := by
    rw [show C = vecMulVec _ _ from rfl,vecMul_vecMulVec,az,zero_smul]
  have t := congrArg (atCol r.v) (r.as_axis i j l q v)
  rw [atCol_apply,atCol_apply,show C = vecMulVec _ _ from rfl,outer_apply,outer_apply,
    r.yv,one_smul] at t
  exact nx (Submodule.mem_span_singleton.mpr ⟨_,Subtype.ext t.symm⟩)

theorem Twin.high_opposite {r s : Radial 40} (m : r.Twin s) (o : r.Selected)
    (f : r.BroadColumns) (h : 16 ≤ finrank ℂ r.simult) : 17 ≤ finrank ℂ s.simult := by
  have size : 4 * finrank ℂ r.Q < 3 * finrank ℂ r.G := by
    rcases o.high f h with l | ⟨_,_,_,_,c,g⟩
    · unfold ManyRows at l; omega
    omega
  obtain ⟨t,see⟩ := m.sees
  obtain ⟨u,v,d⟩ := m.front.row
  obtain ⟨w,hw⟩ := d.onto (-t,1)
  have a : r.score w = -t := congrArg Prod.fst hw
  have b : r.scoreN w = 1 := congrArg Prod.snd hw
  obtain ⟨φ,lp⟩ := r.lost_exists (q := s.p) m.front m.scores w size
  obtain ⟨_,⟨z,hz,rfl⟩,e⟩ := r.lost_transmits m.toMirror a b lp
  by_contra! bad
  apply no_tangent_small m.toMirror see a b (by omega) hz
  intro p
  apply lp.1
  apply LinearMap.ext
  intro x
  obtain ⟨⟨u',v'⟩,rfl⟩ := r.imageJ.mkQ_surjective x
  rw [e,p,LinearMap.zero_apply]
  exact dotProduct_zero _

end Rank41.Radial

#print axioms Rank41.Radial.no_tangent_small
#print axioms Rank41.Radial.Twin.high_opposite
