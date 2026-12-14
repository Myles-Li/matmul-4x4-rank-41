import OuterPoint

/-! # Dimension of the obstruction at a column fibre -/

noncomputable section
namespace Rank41.Restriction
open Module Matrix Rank41.Incidence

open CoefficientRankSum RectangularCompletion

open Filter Motion


variable {ι : Type} [Fintype ι] {G : Square ℂ ι} {D : Submodule ℂ V}
    {T : Submodule ℂ Mat4} {x y : V}

variable (G x y)
abbrev Xword := pack G (vecMulVec x y)
abbrev reduced := (LinearMap.range (Xword G x y)).mkQ
abbrev obstacle := (reduced G x y).domRestrict (LinearMap.ker (out G))

variable {G x y}

theorem Point.hits (p : Point G D T x y) (c : CorrectOn G T)
    {M : Mat4} (h : Xword G x y M = 0) : D ≤ LinearMap.ker (applyMat M) := by
  have kill (B : Mat4) (b : B ∈ T) (hB : Stays G (vecMulVec x y) B) :
      M * B = 0 := by
    have t : send G M B = 0 := by
      funext i
      exact mul_eq_zero.mpr ((mul_eq_zero.mp (congrFun h i)).imp_right (hB i))
    rw [← show out G (send G M B) = M * B from c B b M,t,map_zero]
  have a := kill (vecMulVec x y) p.row (fun _ e => e)
  rw [mul_vecMulVec,vecMulVec_eq_zero] at a
  intro z hz
  obtain ⟨v,b,hb⟩ := p.lift z hz
  have f := kill _ b hb
  rw [Matrix.mul_sub,mul_vecMulVec,mul_vecMulVec,a.resolve_right p.ny,zero_vecMulVec,
    sub_zero,vecMulVec_eq_zero] at f
  exact f.resolve_right p.ny

theorem Point.budget (p : Point G D T x y) (c : CorrectOn G T) :
    rk (out G) + 4 * finrank ℂ D + rk (obstacle G x y) ≤ Fintype.card ι + 4 := by
  let L := Xword G x y
  let R := applyMat.domRestrict (LinearMap.ker L)
  have inj : Function.Injective R := fun _ _ e => Subtype.ext (applyMat_inj e)
  have lim := rk_vanish R D (fun u => p.hits c u.property)
  rw [rk,LinearMap.finrank_range_of_inj inj,dimV] at lim
  have a := L.finrank_range_add_finrank_ker
  rw [dimM] at a
  have d := D.finrank_le
  rw [dimV] at d
  let U := (out G).comp L
  have b : rk U ≤ 4 := by
    have sub : LinearMap.range U ≤ LinearMap.range (colOuter y) := by
      rintro _ ⟨M,rfl⟩
      exact ⟨M *ᵥ x,(mul_vecMulVec M x y).symm.trans (c _ p.row _).symm⟩
    exact (Submodule.finrank_mono sub).trans ((colOuter y).finrank_range_le.trans dimV.le)
  let W := L.domRestrict (LinearMap.ker U)
  have sub : LinearMap.range W ≤ (LinearMap.ker (obstacle G x y)).map (LinearMap.ker (out G)).subtype := by
    rintro _ ⟨M,rfl⟩
    exact ⟨⟨W M,M.property⟩,(Submodule.Quotient.mk_eq_zero _).mpr ⟨M.val,rfl⟩,rfl⟩
  have f := Submodule.finrank_mono sub
  rw [Submodule.finrank_map_subtype_eq] at f
  have k := rk_restrict U L
  have s := (obstacle G x y).finrank_range_add_finrank_ker
  have q := (out G).finrank_range_add_finrank_ker
  rw [finrank_pi] at q
  unfold rk at *
  unfold W at f
  omega

end Rank41.Restriction

#print axioms Rank41.Restriction.Point.budget
