import HorizontalWeak

/-! # The first projection contains all physical blocks on the horizontal three-space -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r} {d : Chart t}
open CoefficientRankSum RectangularCompletion

open Horizontal
namespace Drop
variable {v b : V} (g : Drop d v)
include g


theorem lift (m : Model d) {T : Tensor 40} (k : T ∈ t.pool) (z : T v = 0) :
    Realizes r m.firstImage T := by
  intro M a h
  obtain ⟨U,p⟩ := g.left k z
  let M' : firstSlot r := ⟨M,a⟩
  have u (c) : restrictRows r U M' c ∈ muted t d.j := by
    rw [restrict_at]
    have e := d.second_iff.mp p
    refine ⟨((t.pool_iff _).mp e.2.1).2 _,?_⟩
    have l := e.2.2 (vecMul c M)
    rw [h,map_zero,zero_add] at l
    exact l
  obtain ⟨Z,y,S,l,N,P,e⟩ := g.jump.repair u
  obtain ⟨x,i⟩ := m.matched.ge p
  obtain ⟨w,j⟩ := m.matched.ge (d.vertical y)
  obtain ⟨q,f⟩ := m.matched.ge (d.vertical l)
  have c : m.p (m.left x) = T := congrArg Prod.fst i
  have b : m.p (m.right x) = U := congrArg Prod.snd i
  have s : m.p (m.left w) = 0 := congrArg Prod.fst j
  have o : m.p (m.right w) = Z := congrArg Prod.snd j
  have r' : m.p (m.left q) = 0 := congrArg Prod.fst f
  have z' : m.p (m.right q) = S := congrArg Prod.snd f
  have k' := m.repair_weak (M := M') (N := N) (P := P) (x := x) (z := w)
    (by rw [c];exact h) s r' (by rw [b,o,z'];exact fun u => (restrict_at _ _ _ _).symm.trans (e u))
  refine ⟨_,⟨_,k',rfl⟩,?_⟩
  have zero (A : Mat4) : blocks r.F A 0 = 0 := by
    ext i j
    exact congrFun (map_zero (readAt r.F A)) j
  simp only [map_add,map_smul,m.readout_at,c,s,r',zero,LinearMap.fst_apply,add_zero,smul_zero]
  rfl

end Drop
end Rank41.Ten

#print axioms Rank41.Ten.Drop.lift
