import ExtnMinor
import TwvLayer

/-! # Counting independent quadratic minors by contraction -/

noncomputable section
namespace Rank41.Minor
open Module Matrix Rank41.Incidence

open Radial Motion Filter


open Extn
variable {X : Type} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    {P Q : X →ₗ[ℂ] T}

def pairs : ℕ → ℕ
  | 0 => 0
  | d+1 => pairs d + d

theorem separating (h : LinearPencil.Free P Q) (d : 0 < finrank ℂ X) :
    ∃ (l : Form) (y : X), l (Q y) ≠ 0 ∧ ∀ x, l (P x) = 0 := by
  have m : ∃ y, Q y ∉ LinearMap.range P := by
    by_contra! bad
    have t := LinearPencil.growth h (U := ⊤) (W := LinearMap.range P)
      (by rwa [finrank_top]) (fun x _ => ⟨x,rfl⟩) (fun x _ => bad x)
    rw [finrank_top,LinearMap.finrank_range_of_inj h.left] at t
    exact lt_irrefl _ t
  obtain ⟨y,hy⟩ := m
  obtain ⟨l,nl,k⟩ := Submodule.exists_le_ker_of_notMem hy
  exact ⟨l,y,nl,fun x => k (show P x ∈ LinearMap.range P from ⟨_,rfl⟩)⟩

theorem count (d : ℕ) :
    ∀ {X : Type} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
      {P Q : X →ₗ[ℂ] T}, LinearPencil.Free P Q → d ≤ finrank ℂ X →
      ∀ S : Submodule ℂ Quad, (∀ x y, minor (P x) (P y) (Q x) (Q y) ∈ S) →
        pairs d ≤ finrank ℂ S := by
  induction d with
  | zero => intros; exact Nat.zero_le _
  | succ d ih =>
    intro X _ _ _ P Q f hi S k
    obtain ⟨l,y,ny,e⟩ := separating f (by omega)
    let D := LinearMap.ker (l.comp Q)
    let L : Quad →ₗ[ℂ] T := LinearMap.applyₗ l
    have hd : d ≤ finrank ℂ D := by
      have t := (l.comp Q).finrank_range_add_finrank_ker
      have u := (LinearMap.range (l.comp Q)).finrank_le
      rw [finrank_self] at u
      unfold D
      omega
    have sub : D.map P ≤ S.map L := by
      rintro _ ⟨x,hx,rfl⟩
      apply (Submodule.smul_mem_iff _ ny).mp
      refine ⟨_,k x y,?_⟩
      change minor _ _ _ _ l = _
      rw [minor_apply,e x,e y,show l (Q x) = 0 from hx]
      simp
    have a := Submodule.finrank_mono sub
    rw [← LinearMap.range_domRestrict,LinearMap.finrank_range_of_inj
      (f.left.comp D.subtype_injective : Function.Injective (P.domRestrict D))] at a
    have p : LinearPencil.Free (P.domRestrict D) (Q.domRestrict D) :=
      ⟨f.left.comp D.subtype_injective,f.right.comp D.subtype_injective,
        fun c x h => Subtype.ext (f.apart c x.val h)⟩
    have low := ih p hd (S ⊓ LinearMap.ker L) (by
      intro x t
      refine ⟨k _ _,?_⟩
      change minor (P x.val) (P t.val) (Q x.val) (Q t.val) l = 0
      rw [minor_apply,e x.val,e t.val,show l (Q x.val) = 0 from x.property,
        show l (Q t.val) = 0 from t.property]
      simp)
    rw [pairs,add_comm,← Twv.balance S L]
    exact Nat.add_le_add (hd.trans a) low

end Rank41.Minor

#print axioms Rank41.Minor.count
