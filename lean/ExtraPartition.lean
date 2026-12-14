import ExtraUniform

/-! # Each of the two groups has proportional contributions to every product -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter

open Poles
variable {r : Radial 40} {s : Split r} {b : V} {B : r.pairSpace} {J : Finset (Fin 40)}


open Minor

namespace Double
variable (q : Double s b B)
include q


theorem same {i j : Fin 40} (hi : i ∈ s.block) (hj : j ∈ s.block)
    (e : q.slope i = q.slope j) : sample r b i = sample r b j := by
  rw [q.linear hi hj,e,sub_self,zero_smul,add_zero]

theorem part_scale (reg : Uniform r b) {M : Mat4} (a : r.A M = 0) (n : r.N M = 0) (x : T)
    (j : Fin 40) (hj : j ∈ s.block) : ∃ v : ℂ, ∀ i ∈ s.block,
      q.slope i = q.slope j → send r.F M (s.H b B x) i = v * s.k i := by
  obtain ⟨Q,_,_,t⟩ := q.realize 1 0
  let f := sample r b j
  let D := f (Q f)
  refine ⟨read r M j * (f x / D - q.channel x),?_⟩
  intro i hi h
  have u := q.same hi hj h
  have v := reg i j u M a n
  have e : word r B i * D = s.k i := by
    have k := t i
    rw [sumQuad_apply,u,zero_mul,add_zero,one_mul] at k
    exact k
  have nd : D ≠ 0 := fun c => (s.in_block i).mp hi (by rw [← e,c,mul_zero])
  have w := congrFun (s.H_eq q.pt.g q.m x) i
  rw [Pi.add_apply,Pi.smul_apply,smul_eq_mul,scaled_shot q.pt.g,u] at w
  have y : send r.F M (s.H b B x) = read r M * send r.F r.X (s.H b B x) := by
    rw [read_scale,r.scale_x _ (q.pt.g M a n)]
  rw [y,Pi.mul_apply,v,eq_sub_of_add_eq w,← e]
  unfold f
  generalize sample r b j x = c
  change _ * (_ * c - q.channel x * _) = _
  field_simp

theorem split_at (reg : Uniform r b) {i j : Fin 40}
    (hi : i ∈ s.block) (hj : j ∈ s.block)
    (t : ∀ n ∈ s.block, q.slope n = q.slope i ∨ q.slope n = q.slope j) :
    ∃ J : Finset (Fin 40), ∀ x, s.H b B x ∈ allowed r.F (place r s.block J) := by
  classical
  let G := s.block.filter fun l => q.slope l = q.slope i
  refine ⟨G,fun x => allowed_iff.mpr ?_⟩
  intro w nw outw hw M a n
  obtain ⟨d,rfl⟩ := Submodule.mem_span_singleton.mp (q.circ.unique
    ((s.marked_iff w).mp hw) outw)
  have nd : d ≠ 0 := fun e => nw (by rw [e,zero_smul])
  obtain ⟨u,hu⟩ := q.part_scale reg a n x i hi
  obtain ⟨v,hv⟩ := q.part_scale reg a n x j hj
  have e : portion s.block (send r.F M (s.H b B x)) =
      (u-v) • portion G s.k + v • s.k := by
    funext l
    rw [Pi.add_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
    by_cases m : l ∈ s.block
    · rw [portion_in m]
      by_cases k : q.slope l = q.slope i
      · rw [portion_in (show l ∈ G from Finset.mem_filter.mpr ⟨m,k⟩),hu l m k]
        ring
      rw [portion_out (show l ∉ G from fun e => k (Finset.mem_filter.mp e).2),
        hv l m ((t l m).resolve_left k),mul_zero,zero_add]
    rw [portion_out m,portion_out (show l ∉ G from fun e => m (Finset.mem_filter.mp e).1),
      not_ne_iff.mp (mt (s.in_block l).mpr m),mul_zero,mul_zero,zero_add]
  apply Submodule.mem_span_singleton.mpr
  refine ⟨(u-v)/d,?_⟩
  change _ • out r.F (portion G _) = out r.F (portion s.block _)
  rw [e,map_add,map_smul,map_smul,map_smul,map_smul,((r.memS _).mp s.mem.1).1,
    smul_zero,add_zero,smul_smul,div_mul_cancel₀ _ nd]

end Double

end Rank41.Extra

#print axioms Rank41.Extra.Double.split_at
