import ExtraTwo

/-! # Coordinates when two relations survive -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter

open Poles
variable {r : Radial 40} {s : Split r} {b : V} {B : r.pairSpace} {J : Finset (Fin 40)}


open Minor

structure Stage (s : Split r) (b : V) (B : r.pairSpace) : Prop where
  pt : Point r s b
  m : B ∈ r.onPlane b
  nb : B ≠ 0
  circ : s.Circuit

structure Double (s : Split r) (b : V) (B : r.pairSpace) extends Stage s b B where
  dim : finrank ℂ (outsideQuads s b) = 2
  pulse : s.K b ≠ 0
  x : T
  unit : s.coefficient b B x = 1

theorem make_double (a : Stage s b B) (d : finrank ℂ (outsideQuads s b) = 2) :
    Nonempty (Double s b B) := by
  have z : s.K b ≠ 0 := by
    intro e
    have u := a.pt.weight_cap a.m a.nb a.circ
    rw [e,rk,LinearMap.range_zero,finrank_bot,d] at u
    contradiction
  have h := s.needed a.pt.g a.pt.free a.m a.nb
  obtain ⟨x,n⟩ : ∃ x, s.coefficient b B x ≠ 0 := by by_contra! k; exact h (LinearMap.ext k)
  exact ⟨⟨a,d,z,_,show s.coefficient b B ((s.coefficient b B x)⁻¹ • x) = 1 by
    rw [map_smul,smul_eq_mul,inv_mul_cancel₀ n]⟩⟩

namespace Double
variable (q : Double s b B)

abbrev channel (_q : Double s b B) := s.coefficient b B
def slope (i : Fin 40) := sample r b i q.x

include q
theorem reaction (t : T) : s.K b t.1 = q.channel t • s.K b q.x.1 := by
  have e := s.tied q.pt.g q.pt.ready q.m t q.x
  rw [q.unit,one_smul] at e
  exact e

theorem hot : s.K b q.x.1 ≠ 0 := by
  intro n
  apply q.pulse
  apply LinearMap.ext
  intro t
  rw [show s.K b t = _ from q.reaction (t,0,0),n,smul_zero]
  rfl

theorem on_line {t : T} (h : q.channel t = 0) : s.traceOn b t ∈ Extn.line s.k := by
  rw [s.trace_eq,q.circ.kernel,q.reaction,h,zero_smul]

theorem decomposition (t : T) : ∃ a : ℂ,
    s.traceOn b t = a • s.k + q.channel t • s.traceOn b q.x := by
  have k := q.on_line (t := t - q.channel t • q.x) (by
    rw [map_sub,map_smul,show q.channel q.x = 1 from q.unit,smul_eq_mul,mul_one,sub_self])
  obtain ⟨a,h⟩ := Submodule.mem_span_singleton.mp k
  rw [map_sub,map_smul] at h
  exact ⟨a,(sub_eq_iff_eq_add.mp h.symm)⟩

theorem trace_at (t : T) (i : Fin 40) :
    s.traceOn b t i = sample r b i t * s.k i := rfl

theorem linear {i j : Fin 40} (m : i ∈ s.block) (n : j ∈ s.block) :
    sample r b i = sample r b j + (q.slope i - q.slope j) • q.channel := by
  apply LinearMap.ext
  intro t
  obtain ⟨a,h⟩ := q.decomposition t
  have y (l) (v : l ∈ s.block) :
      sample r b l t = a + q.slope l * q.channel t := by
    have e := congrFun h l
    rw [q.trace_at,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,q.trace_at,smul_eq_mul,smul_eq_mul,
      ← mul_assoc,← add_mul,mul_comm (q.channel t)] at e
    exact mul_right_cancel₀ ((s.in_block _).mp v) e
  rw [LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,y _ m,y _ n]
  ring

end Double

end Rank41.Extra

#print axioms Rank41.Extra.Double.linear
#print axioms Rank41.Extra.Double.hot
