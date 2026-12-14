import ThirdColumn
import CrossTangents

/-! # Two independent column and row motions inside a restricted input -/

noncomputable section
namespace Rank41.Restriction
open Module Matrix Rank41.Incidence

open CoefficientRankSum RectangularCompletion


variable {ι : Type} [Fintype ι] {G : Square ℂ ι} {D : Submodule ℂ V}
    {T : Submodule ℂ Mat4} {x y : V}

variable {z w a b : V}

def MotionAt (G : Square ℂ ι) (T : Submodule ℂ Mat4) (x y z a : V) :=
  vecMulVec z y - vecMulVec x a ∈ T ∧
    Stays G (vecMulVec x y) (vecMulVec z y - vecMulVec x a)

theorem motion_eval (c : CorrectOn G T) (p : MotionAt G T x y z a)
    (M : Mat4) (m : M *ᵥ x = 0) :
    out G (pack G (vecMulVec z y - vecMulVec x a) M) = vecMulVec (M *ᵥ z) y := by
  change G.eval M _ = _
  rw [c _ p.1,Matrix.mul_sub,mul_vecMulVec,mul_vecMulVec,m,zero_vecMulVec,sub_zero]

theorem mixed_clear (p : Point G D T x y) (c : CorrectOn G T)
    (m : MotionAt G T x y z a) (l : MotionAt G T x y w b)
    (ind : Apart y a b) (M : Mat4) (mx : M *ᵥ x = 0)
    (h : reduced G x y (pack G (vecMulVec z y - vecMulVec x a) M) = 0)
    (g : reduced G x y (pack G (vecMulVec w y - vecMulVec x b) M) = 0) :
    M *ᵥ z = 0 ∧ M *ᵥ w = 0 := by
  obtain ⟨U,hu,eu⟩ := p.clear c h (motion_eval c m M mx)
  obtain ⟨W,hw,ew⟩ := p.clear c g (motion_eval c l M mx)
  have hit : send G W (vecMulVec z y - vecMulVec x a) =
      send G U (vecMulVec w y - vecMulVec x b) := by
    funext i
    by_cases k : G.right i (vecMulVec x y) = 0
    · simp [m.2 i k,l.2 i k]
    apply mul_left_cancel₀ k
    have u := congrFun hu i
    have v := congrFun hw i
    simp only [Xword,pack,send_apply,LinearMap.coe_mk,AddHom.coe_mk] at u v ⊢
    linear_combination G.right i (vecMulVec z y - vecMulVec x a) * v -
      G.right i (vecMulVec w y - vecMulVec x b) * u
  have t : W * (vecMulVec z y - vecMulVec x a) = U * (vecMulVec w y - vecMulVec x b) :=
    (c _ m.1 W).symm.trans ((congrArg (out G) hit).trans (c _ l.1 U))
  rw [Matrix.mul_sub,Matrix.mul_sub,mul_vecMulVec,mul_vecMulVec,
    mul_vecMulVec,mul_vecMulVec,eu,ew] at t
  have e := congrArg trMat t
  rw [map_sub,map_sub,Pencil.tr_outer,Pencil.tr_outer,Pencil.tr_outer,Pencil.tr_outer] at e
  apply outer_apart (r := -(W *ᵥ z)) (t := -(U *ᵥ w)) ind
  rw [vecMulVec_neg,vecMulVec_neg]
  exact (show ∀ a b c d : Mat4, a-b = c-d → b + -a = d + -c by
    intro a b c d e
    rw [← sub_eq_add_neg,← sub_eq_add_neg,← neg_sub a,← neg_sub c,e]) _ _ _ _ e

abbrev movement (G : Square ℂ ι) (x y z a : V) :=
  ((reduced G x y).comp (pack G (vecMulVec z y - vecMulVec x a))).domRestrict
    (LinearMap.ker (atCol x))

theorem motion_size (p : Point G D T x y) (c : CorrectOn G T)
    (m : MotionAt G T x y z a) : rk (movement G x y z a) ≤ rk (obstacle G x y) := by
  apply Submodule.finrank_mono
  rintro _ ⟨M,rfl⟩
  obtain ⟨d,hd⟩ := normalized_dot p.nx
  let U := vecMulVec (M.val *ᵥ z) d
  let W := send G M.val (vecMulVec z y - vecMulVec x a)
  have e : out G (Xword G x y U) = vecMulVec (M.val *ᵥ z) y := by
    change G.eval U (vecMulVec x y) = _
    rw [c (vecMulVec x y) p.row,mul_vecMulVec,outer_apply,dotProduct_comm,hd,one_smul]
  have u : W - Xword G x y U ∈ LinearMap.ker (out G) := by
    have a : out G W = _ := motion_eval c m M.val M.property
    rw [LinearMap.mem_ker,map_sub,e,a,sub_self]
  refine ⟨⟨_,u⟩,?_⟩
  change reduced G x y (W - _) = reduced G x y W
  rw [map_sub,show reduced G x y (Xword G x y U) = 0 from
    (Submodule.Quotient.mk_eq_zero _).mpr ⟨U,rfl⟩,sub_zero]

end Rank41.Restriction

#print axioms Rank41.Restriction.mixed_clear
#print axioms Rank41.Restriction.motion_size
