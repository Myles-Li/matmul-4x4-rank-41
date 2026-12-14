import ExtraCross

/-! # The contracted first variation lies on a fixed line -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter

open Poles
variable {r : Radial 40} {s : Split r} {b : V} {B : r.pairSpace} {J : Finset (Fin 40)}


open Minor

theorem Stage.skew (p : Stage s b B) {D : T →ₗ[ℂ] Mat4} {u v : V}
    (h : ∀ x, vecMul r.y (D x) + vecMul u (s.H b B x) = 0)
    (l : ∀ x, vecMul b (D x) + vecMul v (s.H b B x) = 0) (x y : T) :
    out r.F (crossTerm r b u v D (s.H b B) x y) =
      (-2 : ℂ) • (tiltPanel r b u v x * s.H b B y) := by
  rw [crossTerm,map_sub,recover r.F r.correct,recover r.F r.correct,liftPair,LinearMap.comp_apply,
    r.adjust_mul _ _ (s.H_row p.pt.g p.pt.ready p.m y).1,rim_eq,tilt_eq,
    Matrix.add_mul,Matrix.add_mul,vecMulVec_mul,vecMulVec_mul,vecMulVec_mul,vecMulVec_mul,
    eq_neg_of_add_eq_zero_left (h y),eq_neg_of_add_eq_zero_left (l y),
    vecMulVec_neg,vecMulVec_neg,neg_smul,two_smul]
  abel

def source (s : Split r) (J : Finset (Fin 40)) := out r.F (portion J s.k)

theorem local_line {N M : Mat4} (h : N ∈ allowed r.F (place r s.block J))
    (m : r.A M = 0 ∧ r.N M = 0) :
    out r.F (portion s.block (send r.F M N)) ∈ Extn.line (source s J) :=
  allowed_iff.mp h s.k s.nonzero ((r.memS _).mp s.mem.1).1
    ((s.marked_iff _).mpr s.supported) M m.1 m.2

theorem Stage.coupled (p : Stage s b B) (two : r.I.card = 2)
    (inH : ∀ x, s.H b B x ∈ allowed r.F (place r s.block J))
    (move : CanShift s b B J) {Q : Extn.Quad} (q : Q ∈ outsideQuads s b) (u v : V) :
    contract Q (fun x y => tiltPanel r b u v x * s.H b B y) ∈ Extn.line (source s J) := by
  obtain ⟨D,w,a,h,l,t⟩ := move u v
  let f := crossTerm r b u v D (s.H b B)
  have e : portion s.block (contract Q f) = contract Q f := by
    funext i
    by_cases hi : i ∈ s.block
    · exact portion_in hi _
    rw [portion_out hi,p.off_zero two q t hi]
  have z : out r.F (contract Q f) ∈ Extn.line (source s J) := by
    rw [← e,contract,map_sum,map_sum]
    apply Submodule.sum_mem
    intro i _
    unfold f crossTerm
    rw [map_sub,map_sub]
    exact Submodule.sub_mem _ (local_line (a _) (panel_cut _))
      (local_line (inH _) (lift_cut _ _ _))
  unfold f contract at z
  rw [map_sum] at z
  simp only [p.skew h l,← Finset.smul_sum] at z
  exact (Submodule.smul_mem_iff _ (by norm_num : (-2 : ℂ) ≠ 0)).mp z

end Rank41.Extra

#print axioms Rank41.Extra.Stage.coupled
