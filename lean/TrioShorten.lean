import TrioDelete

/-! # Removing the second-input pivots before adjusting the output tests -/

noncomputable section
namespace Rank41.Radial.Quint
open Module Matrix Rank41.Incidence Restriction Pencil
open CoefficientRankSum RectangularCompletion Twv

variable {r s : Radial 40} {h k : V}

namespace Trio
variable (a : Trio r s h k)


theorem simplify {l : V} (m : ∀ M ∈ a.remaining, M *ᵥ l = 0)
    {J : Finset Index} (p : Pivots r l J) :
    ∃ G : Square ℂ ↥(a.otherSet \ J), CorrectOn G a.remaining ∧
      ∀ i A, G.left i A = (rotated r).left i.val A := by
  obtain ⟨P,d,e⟩ := p.project
  let I := a.otherSet \ J
  let F := rotated r
  have c : Correct F := transpose_correct (reflect_correct r.F r.correct)
  let G : Square ℂ ↥I := ⟨fun i => F.left i,fun i => F.right i,fun i => P (F.output i)⟩
  refine ⟨G,?_,fun _ _ => rfl⟩
  intro B b M
  let f := fun i => (F.left i M * F.right i B) • P (F.output i)
  have sub : ∀ i, f i ≠ 0 → i ∈ I := by
    intro i t
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_compl.mpr (fun u => t ?_),fun n => t ?_⟩
    · have z : F.right i B = 0 := ((isolated_iff _ _ _ _).mp b).2 i u
      unfold f
      rw [z,mul_zero,zero_smul]
    unfold f
    rw [show P (F.output i) = 0 from e i n,smul_zero]
  have u : G.eval M B = P (F.eval M B) := by
    change (∑ i : ↥I, f i.val) = P (∑ i, (F.left i M * F.right i B) • F.output i)
    rw [map_sum]
    simp only [map_smul]
    exact (Finset.sum_subtype I (fun _ => Iff.rfl) f).symm.trans (Fintype.sum_subset sub)
  rw [u,c M B]
  exact d _ (by rw [← mulVec_mulVec,m _ b,mulVec_zero])

theorem shortened {l : V} (m : ∀ M ∈ a.remaining, M *ᵥ l = 0)
    {J : Finset Index} (p : Pivots r l J) :
    ∃ n, (∃ G : Square ℂ (Fin n), CorrectOn G a.remaining) ∧
      n + rk (a.control (a.otherSet \ J)) = (a.otherSet \ J).card := by
  obtain ⟨G,c,q⟩ := a.simplify m p
  let U := a.control (a.otherSet \ J)
  obtain ⟨f,b⟩ := U.rangeRestrict.exists_rightInverse_of_surjective U.range_rangeRestrict
  let L := trMat.comp ((columnsIn a.D).subtype.comp f)
  have loss (x) (B) (n : B ∈ a.remaining) : L x * B = 0 :=
    inner_zero (f x).property (a.mem_remaining.mp n).1
  have sep (x) (z : ∀ i, G.left i (L x) = 0) : x = 0 := by
    have g : U.rangeRestrict (f x) = x := LinearMap.congr_fun b _
    conv_lhs => rw [← g]
    apply Subtype.ext
    funext i
    have j := z i
    rw [q] at j
    change pairing (r.F.output i.val) (f x).val.transpose.transpose = 0 at j
    rw [transpose_transpose] at j
    exact j
  obtain ⟨n,H,w,t,_⟩ := cancel c L loss sep
  rw [Fintype.card_coe] at w
  exact ⟨n,⟨H,t⟩,w⟩

end Trio

end Rank41.Radial.Quint

#print axioms Rank41.Radial.Quint.Trio.simplify
#print axioms Rank41.Radial.Quint.Trio.shortened
