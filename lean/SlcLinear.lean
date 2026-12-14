import SlcSeparate

/-! # The linear kernel of a singular net of size at most four -/

noncomputable section
namespace Rank41.Slc.Net
open Module Matrix Rank41.Incidence Motion Extn Filter Radial Pencil

variable {X Y : Type} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    [AddCommGroup Y] [Module ℂ Y] [FiniteDimensional ℂ Y]
    (p : Net X Y)

theorem no_big {c : V} (h : p.Big c) : False := by
  obtain ⟨z,nz,az⟩ := p.common h
  let T := line (p.B z)
  let f := T.mkQ.comp p.x
  let g := T.mkQ.comp (p.A.flip z)
  have point (v : V) (nv : f v ≠ 0) : g v ∈ line (f v) := by
    by_contra bad
    have a := generic_independent ((Curve.line c (v-c)).map f) ((Curve.line c (v-c)).map g)
      (a := 1) (by simpa using nv) (by simpa using bad)
    obtain ⟨t,b,ne,k⟩ := ((p.big_curve h (v-c)).and a).exists
    obtain ⟨L,_,s,m,eq⟩ := p.plane_eq b nz az
      (fun l => ne ((Submodule.Quotient.mk_eq_zero _).mpr l))
    obtain ⟨u,hu,w,hw,e⟩ := Submodule.mem_sup.mp (eq.le (s _ m))
    obtain ⟨d,rfl⟩ := Submodule.mem_span_singleton.mp hw
    apply k
    apply Submodule.mem_span_singleton.mpr
    refine ⟨d,?_⟩
    change d • T.mkQ (p.x _) = T.mkQ (p.A _ z)
    rw [← e,map_add T.mkQ,map_smul T.mkQ,show T.mkQ u = 0 from
      (Submodule.Quotient.mk_eq_zero T).mpr hu,zero_add]
  obtain ⟨d,hd⟩ := Slc.same_line (p.rank_quot h nz az) point
  have a : LinearMap.range (p.A.flip (z - d • p.u)) ≤ T := by
    rintro _ ⟨v,rfl⟩
    apply (Submodule.Quotient.mk_eq_zero T).mp
    change T.mkQ (p.A v (z - d • p.u)) = 0
    rw [map_sub,map_smul,map_sub,map_smul]
    exact sub_eq_zero.mpr (hd v)
  have ne : z - d • p.u ≠ 0 := by
    intro e
    exact nz (by rw [sub_eq_zero.mp e,map_smul,p.bu,smul_zero])
  have lo := p.high _ ne
  exact Nat.not_le_of_lt lo ((Submodule.finrank_mono a).trans (line_le _))

theorem factor : ∃ l : V →ₗ[ℂ] ℂ, ∀ c, p.A c (p.G (p.x c)) = l c • p.x c := by
  let K : V →ₗ[ℂ] Y →ₗ[ℂ] Y := (LinearMap.lcomp ℂ Y p.G).comp p.A
  obtain ⟨v,nv⟩ : ∃ v, p.x v ≠ 0 := by
    by_contra! bad
    have h := p.xdim
    rw [show p.x = 0 from LinearMap.ext bad,rk,LinearMap.range_zero,finrank_bot] at h
    contradiction
  refine quadratic_factor p.x K ?_ nv
  intro c
  by_cases nc : p.x c = 0
  · rw [nc,map_zero]; exact Submodule.zero_mem _
  by_contra m
  obtain ⟨w,d,k⟩ := p.outside
  have g := (Curve.line c (d-c)).map p.x
  have f := (Curve.line c (d-c)).bilinear K g
  have a := generic_independent g f (a := 0) (by simpa) (by simpa)
  have b := ((Curve.line c (d-c)).map (p.A.flip w)).map p.U.mkQ
  obtain ⟨t,⟨n,j⟩,z⟩ := (a.and (b.generic_ne (a := 1) (by
    simpa [Submodule.Quotient.mk_eq_zero] using k))).exists
  exact p.no_big (c := c + t • (d-c)) ⟨n,j,w,fun h => z
    ((Submodule.Quotient.mk_eq_zero _).mpr h)⟩

theorem linear :
    ∃ D : V →ₗ[ℂ] X, LinearMap.ker D = line p.y ∧ ∀ c, p.A c (D c) = 0 := by
  obtain ⟨l,h⟩ := p.factor
  let D := p.G.comp p.x - l.smulRight p.u
  have z (c : V) : p.A c (D c) = 0 := by
    change p.A c (p.G (p.x c) - l c • p.u) = 0
    rw [map_sub,map_smul,h]
    exact sub_self _
  have e (c d : V) : p.A c (D d) + p.A d (D c) = 0 := by
    have a := z (c+d)
    rw [add_comm]
    simpa only [map_add,LinearMap.add_apply,z,zero_add,add_zero] using a
  have read (c : V) : p.B (D c) = p.x c := by
    change p.B (p.G (p.x c) - l c • p.u) = p.x c
    rw [map_sub,p.sec _ (p.xm c),map_smul,p.bu,smul_zero,sub_zero]
  have only (w : X) (k : ∀ c, p.A c w = 0) : w = 0 := by
    by_contra nw
    have q := p.high _ nw
    rw [show p.A.flip w = 0 from LinearMap.ext k,rk,LinearMap.range_zero,finrank_bot] at q
    contradiction
  have dy : D p.y = 0 := only _ (fun c => by
    have a := e c p.y
    rwa [p.null,LinearMap.zero_apply,add_zero] at a)
  have db : D p.b ≠ 0 := by
    intro g
    apply p.nonzero
    apply only
    intro c
    have q := e p.b c
    rw [g,map_zero,add_zero] at q
    exact (read c).symm.trans q
  have kx : LinearMap.ker p.x = normalSpace p.y p.b := by
    have l : normalSpace p.y p.b ≤ LinearMap.ker p.x :=
      sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr (show p.A p.y p.u = 0 by
        rw [p.null,LinearMap.zero_apply])) ((Submodule.span_singleton_le_iff_mem _ _).mpr p.bu)
    have s := p.x.finrank_range_add_finrank_ker
    rw [dimV,show finrank ℂ (LinearMap.range p.x) = 2 from p.xdim] at s
    exact (Submodule.eq_of_le_of_finrank_le l (by rw [dim_normalSpace p.yn p.free]; omega)).symm
  refine ⟨D,le_antisymm ?_ ((Submodule.span_singleton_le_iff_mem _ _).mpr dy),z⟩
  intro v hv
  have g : v ∈ LinearMap.ker p.x := LinearMap.mem_ker.mpr (by
    rw [← read,LinearMap.mem_ker.mp hv,map_zero])
  obtain ⟨a,m,b,n,rfl⟩ := Submodule.mem_sup.mp (kx.le g)
  obtain ⟨s,rfl⟩ := Submodule.mem_span_singleton.mp m
  obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp n
  rw [LinearMap.mem_ker,map_add,map_smul,map_smul,dy,smul_zero,zero_add,smul_eq_zero] at hv
  rw [hv.resolve_right db,zero_smul,add_zero]
  exact Submodule.mem_span_singleton.mpr ⟨s,rfl⟩

end Rank41.Slc.Net

#print axioms Rank41.Slc.Net.linear
