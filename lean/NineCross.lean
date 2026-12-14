import NineQuadratic

/-! # A cross relation on the two local lifts -/

noncomputable section
namespace Rank41.Nine
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv
open CoefficientRankSum RectangularCompletion

variable {r s : Radial 40} {t : Twv.Frame r}


open Motion

variable {u w : localSpace r} {x y z a : T}

theorem matched_raw {v : Words 40} (h : ∀ i, word r u i = 0 → v i = 0)
    (p : weight r u x = weight r w y) (q : weight r u z = weight r w a) :
    Twv.raw r.F (first r x) (diag r.F (first r a) v) =
      Twv.raw r.F (first r z) (diag r.F (first r y) v) := by
  apply congrArg (out r.F)
  funext i
  rw [weight_eq,weight_eq] at p q
  have j := match_scalar (a := r.F.left i (first r x)) (b := r.F.left i (first r y))
    (c := r.F.left i (first r z)) (d := r.F.left i (first r a))
    (u := word r u i) (v := word r w i) (congrFun p i) (congrFun q i) (h i)
  rw [mul_assoc,mul_assoc] at j
  exact j

theorem Section.cross (d : Section r s t) (k : RegularAt r.F r.y)
    (p : weight r u x = weight r w y) (q : weight r u z = weight r w a) (i : Fin 4) :
    tailVector r x i • weight r u a + tailVector r a i • weight r u x =
    tailVector r z i • weight r u y + tailVector r y i • weight r u z := by
  rw [d.block,d.block,d.block,d.block,← map_smul,← map_smul,← map_smul,← map_smul,
    ← map_add,← map_add]
  apply congrArg
  apply Matrix.vecMul_injective
  funext c
  obtain ⟨U,_,h,e,v,b,l⟩ := vary k (t.field_ok d.chart.chosen.two u.val)
    (model_zero t u) (t.field_y _) (d.carry u) c
  have m := matched_raw l p q
  rw [d.square u e h b,d.square u e h b] at m
  dsimp only
  rw [vecMul_add,vecMul_add,vecMul_smul,vecMul_smul,vecMul_smul,vecMul_smul,
    blocks_row,blocks_row,blocks_row,blocks_row]
  funext j
  exact congrArg (fun M : Mat4 => M i j) m

end Rank41.Nine

#print axioms Rank41.Nine.matched_raw
#print axioms Rank41.Nine.Section.cross
