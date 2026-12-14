import RadialSize
import RadialAlternating

/-! # Two simultaneous output projections -/

noncomputable section
namespace Rank41.Radial
open Module Matrix Rank41.Incidence
variable {n : ℕ} (r : Radial n)


abbrev obsN := evalCol r.N r.y
abbrev scoreN := evalRow r.N r.x

theorem move_obsN (b : V) : r.obsN (r.move b) = -r.scoreN b := by
  apply eq_neg_of_add_eq_zero_left
  have t := (r.dir_allowed b).2
  rw [dir,tangent,map_add] at t
  exact t

theorem obsN_x : r.obsN r.x = 0 := r.g.nx
theorem obsN_p : r.obsN r.p = 0 := r.pure.np

def look := (probe r.obs).prod (probe r.obsN)
abbrev imageJ := LinearMap.range (r.look.domRestrict r.J)
abbrev G := (V × V) ⧸ r.imageJ
abbrev watch : M4 ℂ →ₗ[ℂ] r.G := r.imageJ.mkQ.comp r.look

theorem look_outer (u w : V) : r.look (vecMulVec u w) = (r.obs u • w,r.obsN u • w) :=
  Prod.ext (probe_outer _ _ _) (probe_outer _ _ _)

@[simp] theorem look_x (w : V) : r.look (vecMulVec r.x w) = 0 := by
  rw [look_outer,r.obs_x,r.obsN_x,zero_smul]
  rfl

@[simp] theorem look_p (w : V) : r.look (vecMulVec r.p w) = 0 := by
  rw [look_outer,r.obs_p,r.obsN_p,zero_smul]
  rfl

theorem dim_G : 8 + finrank ℂ r.E ≤ finrank ℂ r.J + finrank ℂ r.G := by
  let L := r.edge.codRestrict r.J (fun z => r.from_E z.property)
  have inj : Function.Injective L := fun _ _ eq => r.edge_inj (congrArg Subtype.val eq)
  have le : LinearMap.range L ≤ LinearMap.ker (r.look.domRestrict r.J) := by
    rintro _ ⟨z,rfl⟩
    change r.look (vecMulVec r.p z.val.1 - vecMulVec r.x z.val.2) = 0
    rw [map_sub,r.look_p,r.look_x,sub_zero]
  have a := Submodule.finrank_mono le
  rw [LinearMap.finrank_range_of_inj inj] at a
  have v := (r.look.domRestrict r.J).finrank_range_add_finrank_ker
  change finrank ℂ r.imageJ + _ = _ at v
  have x := r.imageJ.finrank_quotient_add_finrank
  rw [finrank_prod,show finrank ℂ V = 4 by simp [V,V4]] at x
  change finrank ℂ r.G + _ = _ at x
  omega

theorem watch_zero {w : M4 ℂ} (h : w ∈ r.J) : r.watch w = 0 :=
  (Submodule.Quotient.mk_eq_zero _).mpr ⟨⟨w,h⟩,rfl⟩

theorem watch_vanishes (b : V) : r.both ≤ LinearMap.ker
    (r.watch.comp ((r.decode (r.dir b)).domRestrict r.S)) := by
  apply sup_le
  · rintro _ ⟨B,rfl⟩
    have hy : vecMul r.y B.val = 0 := B.property
    change r.watch (r.decode (r.dir b) (send r.F r.X B)) = 0
    rw [decode_x _ _ (r.dir_kept b)]
    simp only [dir,tangent,Matrix.add_mul,vecMulVec_mul,hy,vecMulVec_zero,zero_add,
      watch,LinearMap.comp_apply,r.look_x,map_zero]
  · rintro _ ⟨B,rfl⟩
    change r.watch (r.decode (r.dir b) (send r.F r.P B)) = 0
    have h : r.watch (r.decode r.P (r.raw b B.val)) = 0 :=
      r.watch_zero ((r.J_mem _).mpr ⟨_,r.raw_mem b B,rfl⟩)
    rw [raw,LinearMap.sub_apply,LinearMap.comp_apply (send r.F r.X),map_sub,
      r.decode_x r.P (r.g.pure_respects r.pure),map_sub,sub_eq_zero] at h
    rw [decode_exchange,h,vecMulVec_mul,watch,LinearMap.comp_apply,r.look_p,map_zero]

def watchMove (b : V) : r.Q →ₗ[ℂ] r.G := r.both.liftQ _ (r.watch_vanishes b)

theorem look_correction (b t : V) (B : M4 ℂ) :
    r.look (r.dir b * rowOuter r.v (atRow t B)) =
      -(r.score b • vecMul t B,r.scoreN b • vecMul t B) := by
  simp only [dir,tangent,rowOuter_apply,atRow_apply,
    Matrix.add_mul,vecMulVec_mul,vecMul_vecMulVec,r.yv,one_smul,map_add,look_x,add_zero]
  simp only [look_outer,r.move_obs,r.move_obsN,neg_smul]
  rfl

theorem watch_alternating (b t : V) (B : r.U) :
    r.watchMove b (r.firstMove t B) - r.watchMove t (r.firstMove b B) =
    r.imageJ.mkQ ((r.score b • vecMul t B.val, r.scoreN b • vecMul t B.val) -
      (r.score t • vecMul b B.val, r.scoreN t • vecMul b B.val)) := by
  change r.watch (r.decode (r.dir b) (r.raw t B.val)) -
    r.watch (r.decode (r.dir t) (r.raw b B.val)) = _
  simp only [raw,LinearMap.sub_apply,LinearMap.comp_apply,map_sub,
    r.decode_x _ (r.dir_kept _)]
  rw [decode_exchange]
  rw [r.look_correction b t B.val,r.look_correction t b B.val,map_neg,map_neg]
  abel

end Rank41.Radial

#print axioms Rank41.Radial.dim_G
#print axioms Rank41.Radial.watch_alternating
