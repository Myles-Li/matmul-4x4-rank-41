import ExtraBlock

/-! # At most five exceptional coordinates by transposing the output test -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter

open Poles
variable {r : Radial 40} {s : Split r} {b : V} {B : r.pairSpace} {J : Finset (Fin 40)}


namespace Split
variable (s)

def traceOn (b : V) := (LinearMap.mulRight ℂ s.k).comp ((read r).comp (r.panel b))

theorem trace_eq (x : T) : s.traceOn b x = r.scale (r.panel b x) s.k :=
  read_scale _ _

theorem trace_bound (c : s.Circuit) :
    rk (s.traceOn b) ≤ rk (s.K b) + 1 := by
  let U := LinearMap.range (s.traceOn b)
  have l : U ⊓ LinearMap.ker (out r.F) ≤ line s.k := by
    rintro w ⟨⟨x,rfl⟩,z⟩
    exact c.unique (by rw [trace_eq]; exact s.scaled _) z
  have e : U.map (out r.F) ≤ LinearMap.range (s.K b) := by
    rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
    exact ⟨x.1,by rw [trace_eq]; exact (r.read_panel s.mem _ _).symm⟩
  exact (Twv.balance U (out r.F)).ge.trans (Nat.add_le_add (Submodule.finrank_mono e)
    ((Submodule.finrank_mono l).trans (line_le _)))

theorem vanish (g : r.Covered) {x : T} (h : x ∈ LinearMap.ker (s.traceOn b))
    (i : Fin 40) (hi : i ∈ r.I ∪ s.block) : r.F.left i (r.panel b x) = 0 := by
  rcases Finset.mem_union.mp hi with a|a
  · exact r.panel_off g _ _ _ (r.silent _ a)
  have z := congrFun (LinearMap.mem_ker.mp h) i
  rw [trace_eq,scale_apply,Pi.zero_apply] at z
  exact (div_eq_zero_iff.mp ((mul_eq_zero.mp z).resolve_right ((s.in_block _).mp a))).resolve_right
    (r.active_nonzero _ (Finset.disjoint_right.mp s.active_block a))

end Split

namespace Point
variable (p : Point r s b)
include p

theorem block_budget (m : B ∈ r.onPlane b) (nb : B ≠ 0) (c : s.Circuit) :
    finrank ℂ (blends (LinearMap.ker (s.traceOn b))) ≤
      finrank ℂ (outKer r.F (r.I ∪ s.block)) := by
  rw [← p.embed m nb]
  apply Submodule.finrank_mono
  apply Submodule.map_le_iff_le_comap.mpr
  apply Submodule.span_le.mpr
  rintro _ ⟨x,hx,y,rfl⟩
  rw [SetLike.mem_coe,Submodule.mem_comap,weighted_blend]
  apply Submodule.smul_mem
  rw [outKer_mem]
  constructor
  · change heat r b B x y = 0
    have z : s.K b x.1 = 0 := (c.kernel (b := b) x).mp (by
      rw [← s.trace_eq,LinearMap.mem_ker.mp hx]; exact Submodule.zero_mem _)
    rw [heat_swap,s.heat_value p.g p.ready m,z,smul_zero]
  intro i hi
  rw [scale_apply,shot_apply,send_apply,s.vanish p.g hx i hi,zero_mul,mul_zero]

theorem five (m : B ∈ r.onPlane b) (nb : B ≠ 0) (c : s.Circuit)
    (two : r.I.card = 2) :
    s.block.card ≤ 5 ∧ (s.K b = 0 → s.block.card ≤ 3) := by
  have a := p.block_budget m nb c
  have d := s.clear p.ready c p.g
  have y := (s.traceOn b).finrank_range_add_finrank_ker
  rw [dimT] at y
  have e := s.trace_bound (b := b) c
  have u := (p.ready b).dim
  unfold rk at e u
  have w := blends_size (LinearMap.ker (s.traceOn b))
  have f : 4 ≤ finrank ℂ (LinearMap.ker (s.traceOn b)) := by omega
  have l : finrank ℂ (LinearMap.ker (s.traceOn b)) ≤ 6 := by omega
  have h : s.K b = 0 → 5 ≤ finrank ℂ (LinearMap.ker (s.traceOn b)) := by
    intro z
    rw [z,LinearMap.range_zero,finrank_bot] at e
    omega
  interval_cases q : finrank ℂ (LinearMap.ker (s.traceOn b)) <;> constructor
    <;> first | omega | (intro z; have := h z; omega)

end Point

end Rank41.Extra

#print axioms Rank41.Extra.Split.trace_bound
#print axioms Rank41.Extra.Point.five
