import ExtraAligned

/-! # The exceptional quadratic pays its own first variation -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter

open Poles
variable {r : Radial 40} {s : Split r} {b : V} {B : r.pairSpace} {J : Finset (Fin 40)}


open Minor

theorem Split.horizontal_same (s : Split r) (t : T) :
    s.coefficient b B (horizontal t) = s.coefficient b B t := by
  have h : horizontal t + Extn.radial t.2.1 t.2.2 = t := by
    ext <;> simp [horizontal,Extn.radial]
  have e := congrArg (s.coefficient b B) h
  rwa [map_add,s.radial_zero,add_zero] at e

theorem Split.variation_same (s : Split r) {c : V} {C : r.pairSpace} (t : T) :
    s.β (variation r b c B C (horizontal t)) = s.β (variation r b c B C t) := by
  rw [variation,LinearMap.add_apply,LinearMap.add_apply,map_add,map_add]
  exact congrArg (· + s.β (samples r c B t)) (s.horizontal_same t)

namespace Double
variable (q : Double s b B)
include q

theorem aligned_fit (k : s.Moves b) (a : ℂ)
    {L : Extn.Form} (p : Aligned q (fun i => a + q.slope i) L)
    {Q : Extn.Quad} (m : Q ∈ outsideQuads s b) (one : q.channel (Q q.channel) = 1)
    (eq : ∀ i : Fin 40, word r B i * sumQuad (sample r b) Q i = (a + 1*q.slope i)*s.k i)
    {c : V} {C : r.pairSpace} (travel : r.slice b C + r.slice c B = 0) :
    out r.F (weighted r b C Q) + s.K c (Q q.channel).1 =
      s.β (variation r b c B C (Q q.channel)) • s.K b q.x.1 := by
  let t := Q q.channel
  let v := s.β (variation r b c B C t)
  have u : q.channel (horizontal t) = 1 := (s.horizontal_same t).trans one
  obtain ⟨w,e⟩ := p.identity k travel t u
  have h : weighted r b C Q + s.traceOn c (horizontal t) =
      v • (a • s.k + s.traceOn b q.x) + w • s.k := by
    funext i
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,q.trace_at]
    by_cases n : i ∈ s.block
    · have d := eq i
      rw [one_mul,← p.ratio i n] at d
      have d₁ : sumQuad (sample r b) Q i = (a+q.slope i)^2 :=
        mul_left_cancel₀ (q.seen _ n) (by rw [d]; ring)
      have y := e i n
      rw [s.variation_same,add_mul] at y
      rw [weighted_at,d₁]
      exact y
    have z : i ∉ {j | s.k j ≠ 0} := mt (s.in_block i).mpr n
    rw [s.trace_eq,scale_apply,supported_quad (B := C) m i z,not_ne_iff.mp z]
    ring
  have j := congrArg (out r.F) h
  have r0 (b : V) (x : T) : out r.F (s.traceOn b x) = s.K b x.1 := by
    rw [s.trace_eq]; exact r.read_panel s.mem b x
  rw [map_add,map_add,map_smul,map_smul,map_add,map_smul,((r.memS _).mp s.mem.1).1,
    r0,r0,smul_zero,smul_zero,zero_add,add_zero] at j
  exact j

end Double

end Rank41.Extra

#print axioms Rank41.Extra.Double.aligned_fit
