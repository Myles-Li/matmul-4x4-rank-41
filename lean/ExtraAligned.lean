import ExtraPulse

/-! # A common tangent scalar for all proportional readings -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter

open Poles
variable {r : Radial 40} {s : Split r} {b : V} {B : r.pairSpace} {J : Finset (Fin 40)}


open Minor

structure Aligned (q : Double s b B) (d : Fin 40 → ℂ) (L : Extn.Form) : Prop where
  ratio : ∀ i ∈ s.block, word r B i * d i = s.k i
  form : ∀ i ∈ s.block, sample r b i = L + d i • q.channel

namespace Aligned
variable {q : Double s b B} {d : Fin 40 → ℂ} {L : Extn.Form} (p : Aligned q d L)
include p

theorem collinear {i} (h : i ∈ s.block) (x : T) :
    s.seenAt i b B x = word r B i * L (horizontal x) := by
  rw [s.pulse q.pt.g q.m,p.form i h,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
    ← p.ratio _ h]
  change _ - _ * q.channel _ = _
  ring

theorem response (k : s.Moves b) {c : V} {C : r.pairSpace}
    (travel : r.slice b C + r.slice c B = 0) (x : T) :
    ∃ w : ℂ, ∀ i ∈ s.block, s.seenAt i b C x + s.seenAt i c B x =
      word r C i * L (horizontal x) + word r B i * w := by
  obtain ⟨j,n,_⟩ := q.exists_different
  obtain ⟨w,e⟩ : ∃ w : ℂ, s.seenAt j b C x + s.seenAt j c B x =
      word r C j * L (horizontal x) + word r B j * w := by
    refine ⟨(s.seenAt j b C x + s.seenAt j c B x - word r C j * L (horizontal x)) / word r B j,?_⟩
    rw [mul_div_cancel₀ _ (q.seen j n),add_sub_cancel]
  refine ⟨w,?_⟩
  intro i m
  let t := word r B i / word r B j
  have z : word r B i = t * word r B j := (div_mul_cancel₀ _ (q.seen j n)).symm
  have y : s.seenAt i b B = t • s.seenAt j b B := by
    apply LinearMap.ext
    intro x
    rw [LinearMap.smul_apply,smul_eq_mul,p.collinear m,p.collinear n,z,mul_assoc]
  obtain ⟨a,t₁,t₂⟩ := q.pair_differential k z y travel
  have u := LinearMap.congr_fun t₂ x
  simp only [LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul] at u
  rw [u,p.collinear n,e,t₁,z]
  ring

theorem identity (k : s.Moves b) {c : V} {C : r.pairSpace}
    (travel : r.slice b C + r.slice c B = 0) (x : T)
    (e : q.channel (horizontal x) = 1) :
    ∃ w : ℂ, ∀ i ∈ s.block,
      word r C i * (d i)^2 + sample r c i (horizontal x) * s.k i =
      s.β (variation r b c B C (horizontal x)) * (d i * s.k i) + w * s.k i := by
  obtain ⟨w,h⟩ := p.response k travel x
  refine ⟨w,?_⟩
  intro i m
  have v := h i m
  rw [s.pulse_move q.pt.g travel,p.form i m,LinearMap.add_apply,LinearMap.smul_apply,
    e,smul_eq_mul,mul_one,← p.ratio _ m] at v
  rw [← p.ratio _ m]
  linear_combination d i * v

end Aligned

end Rank41.Extra

#print axioms Rank41.Extra.Aligned.identity
