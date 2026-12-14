import TwvDetect

/-! # Two column coordinates for the lifted row map -/

noncomputable section
namespace Rank41.Twv
open Module Matrix Rank41.Incidence Rank41.Radial
variable {n : ℕ} {r : Radial n}


namespace Basis
variable (b : Basis r)

abbrev x₁ : r.pairSpace := b.u.symm (1,0)
abbrev x₂ : r.pairSpace := b.u.symm (0,1)

def rows : Mat4 →ₗ[ℂ] V × V :=
  ((LinearMap.applyₗ b.x₁).comp b.toFrame.R).prod
    ((LinearMap.applyₗ b.x₂).comp b.toFrame.R)

theorem coords (u : r.pairSpace) : (b.u u).1 • b.x₁ + (b.u u).2 • b.x₂ = u := by
  apply b.u.injective
  simp [x₁,x₂]

theorem rows_zero (M : Mat4) : b.rows M = 0 ↔ b.toFrame.R M = 0 := by
  constructor
  · intro h
    apply LinearMap.ext
    intro w
    have e := congrArg (b.toFrame.R M) (b.coords w)
    rw [map_add,map_smul,map_smul,show b.toFrame.R M b.x₁ = 0 from congrArg Prod.fst h,
      show b.toFrame.R M b.x₂ = 0 from congrArg Prod.snd h,smul_zero,smul_zero,add_zero] at e
    exact e.symm
  · intro h
    change (b.toFrame.R M b.x₁,b.toFrame.R M b.x₂) = 0
    rw [h]
    rfl

theorem apply_coords (v : V) (q : r.pairSpace →ₗ[ℂ] V) :
    b.toFrame.applyT (b.p v) q =
      vecMulVec (b.C *ᵥ v) (q b.x₁) + vecMulVec (b.D *ᵥ v) (q b.x₂) := by
  apply Matrix.vecMul_injective
  funext c
  dsimp only
  have e := congrArg q (b.coords (b.toFrame.T c (b.p v)))
  rw [b.coord,map_add,map_smul,map_smul] at e
  rw [b.toFrame.applyT_row,vecMul_add,vecMul_vecMulVec,vecMul_vecMulVec]
  exact e.symm

theorem dimW : finrank ℂ b.W ≤ 8 := by
  obtain ⟨u,_,_,_,_,f⟩ := b.faithful_seed
  let v := b.initial u
  let H := ((atCol (b.C *ᵥ v)).prod (atCol (b.D *ᵥ v))).domRestrict b.W
  have i : Function.Injective H := by
    apply (injective_iff_map_eq_zero _).mpr
    intro M h
    apply Subtype.ext
    apply f _ (b.W_mem.mp M.property).1
    apply b.seed_zero M.property
    intro q
    have z := b.apply_coords v q
    rw [show b.p v = _ from b.p_initial u] at z
    rw [z,Matrix.mul_add,mul_vecMulVec,mul_vecMulVec,
      show M.val *ᵥ b.C *ᵥ v = 0 from congrArg Prod.fst h,
      show M.val *ᵥ b.D *ᵥ v = 0 from congrArg Prod.snd h,
      zero_vecMulVec,zero_vecMulVec,zero_add]
  have e := LinearMap.finrank_le_finrank_of_injective i
  rwa [finrank_prod,dimV] at e

theorem panel_W : finrank ℂ b.W ≤ finrank ℂ (panel b.W b.C b.D) := by
  obtain ⟨a,d,ok⟩ := b.faithful_col
  let L := (post (b.col a d)).domRestrict b.W
  have inj : Function.Injective L := by
    apply (injective_iff_map_eq_zero _).mpr
    intro M h
    exact Subtype.ext (ok _ M.property h)
  have le : LinearMap.range L ≤ panel b.W b.C b.D := by
    rintro _ ⟨M,rfl⟩
    change M.val * (a • b.C + d • b.D) ∈ _
    rw [Matrix.mul_add,Matrix.mul_smul,Matrix.mul_smul]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (west _ _ M.property))
      (Submodule.smul_mem _ _ (east _ _ M.property))
  simpa only [LinearMap.finrank_range_of_inj inj] using Submodule.finrank_mono le

end Basis

end Rank41.Twv

#print axioms Rank41.Twv.Basis.dimW
#print axioms Rank41.Twv.Basis.panel_W
