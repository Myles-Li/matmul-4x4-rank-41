import TwvSystem

/-! # Doubling the parameter space in two dimensions -/

noncomputable section
namespace Rank41.Twv
open Module Matrix Rank41.Incidence Rank41.Radial
variable {n : ℕ} {r : Radial n}


theorem split_S (h : finrank ℂ r.Q = 0) {w : Words n} (e : w ∈ r.S) :
    ∃ B C : r.U, send r.F r.X C.val + send r.F r.P B.val = w := by
  have d := r.both.finrank_quotient_add_finrank
  change finrank ℂ r.Q + finrank ℂ r.both = _ at d
  have eq : r.both = ⊤ := Submodule.eq_of_le_of_finrank_le le_top
    (by rw [finrank_top]; omega)
  have k : (⟨w,e⟩ : r.S) ∈ r.both := by rw [eq]; trivial
  obtain ⟨_,⟨C,rfl⟩,_,⟨B,rfl⟩,j⟩ := Submodule.mem_sup.mp k
  exact ⟨B,C,congrArg Subtype.val j⟩

namespace Frame
variable (t : Frame r)

theorem lift_out (a : V) (u : r.pairSpace) :
    out r.F (t.lift a u) = vecMulVec a (t.R r.X u) := by
  rw [t.lift_eq,map_sub,recover _ r.correct,recover _ r.correct,
    r.surface_mul _ _ _ (r.pair_le u.property),vecMulVec_mul,t.phys_off,
    vecMulVec_zero,sub_zero,t.first]

theorem grow (f : t.ZeroCorrection) (dim : finrank ℂ r.Q = 0) :
    Function.Surjective t.lead := by
  intro u
  let B := vecMulVec r.v (t.R r.X u)
  let C := vecMulVec r.v (t.R r.P u)
  have b : vecMul r.y B = t.R r.X u := by rw [show B = _ from rfl,vecMul_vecMulVec,r.yv,one_smul]
  have c : vecMul r.y C = t.R r.P u := by rw [show C = _ from rfl,vecMul_vecMulVec,r.yv,one_smul]
  have h : send r.F r.P B + r.scale r.P (t.lift r.x u) -
      (send r.F r.X C + t.lift r.p u) ∈ r.S := by
    rw [r.memS,map_sub,map_add,map_add,recover _ r.correct,recover _ r.correct,t.lift_out,
      vecMulVec_mul,vecMulVec_mul,b,c,← show r.decode r.P (t.lift r.x u) =
        out r.F (r.scale r.P (t.lift r.x u)) from rfl,t.augmented f r.pure.ap r.pure.np,
      add_comm,sub_self]
    refine ⟨rfl,?_⟩
    intro i hi
    simp [r.silent _ hi,r.g.pure_respects r.pure i (r.silent _ hi),t.lift_off _ _ hi]
  obtain ⟨D,E,eq⟩ := split_S dim h
  refine ⟨⟨(u,B-D.val,C+E.val),?_,?_,?_⟩,rfl⟩
  · change vecMul r.y (B-D.val) = t.R r.X u
    rw [vecMul_sub,b,show vecMul r.y D.val = 0 from D.property,sub_zero]
  · change vecMul r.y (C+E.val) = t.R r.P u
    rw [vecMul_add,c,show vecMul r.y E.val = 0 from E.property,add_zero]
  · change send r.F r.P (B-D.val) + r.scale r.P (t.lift r.x u) =
      send r.F r.X (C+E.val) + t.lift r.p u
    rw [map_sub,map_add,sub_add_eq_add_sub,← eq_sub_iff_add_eq.mp eq]
    abel

theorem seed_range : LinearMap.range t.seed = LinearMap.ker t.lead := by
  apply le_antisymm
  · rintro _ ⟨u,rfl⟩
    rfl
  rintro ⟨⟨a,B,C⟩,_,_,h⟩ ha
  have h0 : a = 0 := ha
  subst a
  dsimp only at h
  rw [map_zero,map_zero,map_zero,add_zero,add_zero] at h
  let u : r.pairSpace := ⟨B,(r.pair_mem _).mpr ⟨C,h.symm⟩⟩
  exact ⟨u,Subtype.ext (Prod.ext rfl (Prod.ext rfl (r.xinj ((r.mate_eq u).trans h))))⟩

set_option backward.isDefEq.respectTransparency false in
theorem dim_sys (f : t.ZeroCorrection) (dim : finrank ℂ r.Q = 0)
    (e : finrank ℂ r.pairSpace = 2) : finrank ℂ t.sys = 4 := by
  have inj : Function.Injective t.seed :=
    fun _ _ h => Subtype.ext (congrArg t.left h)
  have d := LinearMap.finrank_range_add_finrank_ker (K := ℂ) (V := ↥t.sys) (V₂ := ↥r.pairSpace) t.lead
  rw [LinearMap.range_eq_top.mpr (t.grow f dim),finrank_top,
    ← t.seed_range,LinearMap.finrank_range_of_inj inj,e] at d
  exact d.symm

end Frame

end Rank41.Twv

#print axioms Rank41.Twv.Frame.grow
#print axioms Rank41.Twv.Frame.dim_sys
