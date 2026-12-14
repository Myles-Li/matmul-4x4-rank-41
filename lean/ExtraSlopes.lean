import ExtraRealize

/-! # A binary quadratic gives the two possible configurations of the exceptional labels -/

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


theorem form : ∃ A : Extn.Form, ∀ i ∈ s.block,
    sample r b i = A + q.slope i • q.channel := by
  obtain ⟨j,n,_⟩ := q.exists_different
  refine ⟨sample r b j - q.slope j • q.channel,fun i h => ?_⟩
  rw [q.linear h n,sub_smul]
  abel

theorem expand {A : Extn.Form} (a : ∀ i ∈ s.block,
    sample r b i = A + q.slope i • q.channel) {Q : Extn.Quad} (m : Q ∈ outsideQuads s b)
    {i} (h : i ∈ s.block) :
    sumQuad (sample r b) Q i = A (Q A) + 2 * q.channel (Q A) * q.slope i +
      q.channel (Q q.channel) * q.slope i ^ 2 := by
  have k : Extn.Sym Q := blends_sym ⊤ (in_panel Q m.1)
  rw [sumQuad_apply,a i h]
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,k A q.channel]
  ring

theorem coefficients : ∃ a u c d : ℂ,
    ∀ i ∈ s.block, word r B i * (a + u * q.slope i) = s.k i ∧
      (u-1) * q.slope i ^ 2 + (a-d) * q.slope i - c = 0 := by
  obtain ⟨A,h⟩ := q.form
  obtain ⟨Q,m,e,j⟩ := q.realize 1 0
  obtain ⟨R,n,y,l⟩ := q.realize 0 1
  refine ⟨A (Q A),2 * q.channel (Q A),A (R A),2 * q.channel (R A),?_⟩
  intro i hi
  have v := j i
  have w := l i
  rw [q.expand h m hi,e,zero_mul,add_zero,zero_mul,add_zero,one_mul] at v
  rw [q.expand h n hi,y,one_mul,one_mul,zero_add,← v] at w
  refine ⟨v,?_⟩
  apply mul_left_cancel₀ (q.seen _ hi)
  linear_combination -w

theorem alternatives :
    (∃ a : ℂ, ∀ i ∈ s.block, word r B i * (a + q.slope i) = s.k i) ∨
    ∃ i ∈ s.block, ∃ j ∈ s.block, q.slope i ≠ q.slope j ∧
      ∀ t ∈ s.block, q.slope t = q.slope i ∨ q.slope t = q.slope j := by
  obtain ⟨a,u,c,d,k⟩ := q.coefficients
  by_cases m : u = 1
  · exact Or.inl ⟨a,fun i h => by simpa [m] using (k i h).1⟩
  obtain ⟨i,hi,j,hj,n⟩ := q.exists_different
  have z (x) (h : x ∈ s.block) (v : q.slope x ≠ q.slope i) :
      (u-1) * (q.slope x + q.slope i) + (a-d) = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr v)
    linear_combination (k _ h).2 - (k _ hi).2
  refine Or.inr ⟨i,hi,j,hj,n,?_⟩
  intro t h
  by_cases v : q.slope t = q.slope i
  · exact Or.inl v
  right
  apply mul_left_cancel₀ (sub_ne_zero.mpr m)
  linear_combination z t h v - z j hj n.symm

end Double

end Rank41.Extra

#print axioms Rank41.Extra.Double.alternatives
