import StrongPoint
import ActiveWords

/-! # Full output span on a doubly regular chart -/

noncomputable section
namespace Rank41
open Module Matrix Rank41.Incidence


open Pencil

variable {ι : Type} [Fintype ι] {F : Square ℂ ι} {i j : ι} {x y d e c : V}

theorem active_output (h : Correct F) (g : GeneralPoint F i j x y d e c)
    (row : Full (evalRow (F.left i) x) (evalRow (F.left j) x)) (M : Mat4) :
    ∃ w, out F w = M ∧ ∀ k ∈ zeros F (vecMulVec x y), w k = 0 := by
  let X := vecMulVec x y
  let s := zeros F X
  let U := LinearMap.range ((out F).domRestrict (supportedOff s))
  have mem (T : Mat4) (ht : Respects F X T) (B : Mat4) : T * B ∈ U := by
    have off := (off_iff s (send F T B)).mpr (fun k hk => by
      rw [send_apply,ht k ((mem_zeros _ _).mp hk),zero_mul])
    exact ⟨⟨_,off⟩,recover _ h _ _⟩
  obtain ⟨v,yv⟩ := normalized_dot g.toFrame.right_ne
  have mx (w : V) : vecMulVec x w ∈ U := by
    have t := mem X (fun _ hz => hz) (vecMulVec v w)
    rwa [show X = vecMulVec x y from rfl,vecMulVec_mul,vecMul_vecMulVec,yv,one_smul] at t
  have ma (a w : V) : vecMulVec a w ∈ U := by
    obtain ⟨f,l,p⟩ := row
    obtain ⟨b,hb⟩ := p.onto (-(F.left i (vecMulVec a y)),-(F.left j (vecMulVec a y)))
    have bi : F.left i (vecMulVec x b) = -F.left i (vecMulVec a y) := congrArg Prod.fst hb
    have bj : F.left j (vecMulVec x b) = -F.left j (vecMulVec a y) := congrArg Prod.snd hb
    have t := mem (tangent x y a b) (g.inactive a b (by simp [tangent,bi])
      (by simp [tangent,bj])) (vecMulVec v w)
    rw [tangent,Matrix.add_mul,vecMulVec_mul,vecMulVec_mul,vecMul_vecMulVec,yv,one_smul] at t
    exact (Submodule.add_mem_iff_left U (mx _)).mp t
  have all : M ∈ U := by
    induction M using Matrix.induction_on with
    | h_add P Q hp hq => exact U.add_mem hp hq
    | h_std_basis a b t =>
      have v := U.smul_mem t (ma (Pi.single a 1) (Pi.single b 1))
      rwa [unit_outer,Matrix.smul_single,smul_eq_mul,mul_one] at v
  obtain ⟨w,hw⟩ := all
  exact ⟨w.val,hw,(off_iff _ _).mp w.property⟩

namespace Radial
variable {n : ℕ} (r : Radial n)

structure Strong : Prop where
  row : Full (evalRow r.A r.x) (evalRow r.N r.x)
  cov : r.Covered
  free : FreeAt r.F r.y

theorem choose_strong_radial (G : Square ℂ (Fin n)) (h : Correct G) (hn : n ≤ 40) :
    ∃ r : Radial n, r.F = G ∧ r.Strong := by
  obtain ⟨i,j,x,y,d,e,c,g,free,row,cov⟩ := choose_strong G h (by simpa using hn)
  obtain ⟨p,q,P⟩ := Pure.choose g.toFrame
  obtain ⟨v,yv⟩ := normalized_dot g.toFrame.right_ne
  exact ⟨⟨G,h,i,j,x,y,d,e,c,g,p,q,P,v,yv,active_output h g row⟩,rfl,row,cov,free⟩
end Radial

end Rank41

#print axioms Rank41.Radial.choose_strong_radial
