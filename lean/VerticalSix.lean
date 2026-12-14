import VerticalThick

/-! # The value vectors fill the six available coordinates -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r} {d : Chart t}
open CoefficientRankSum RectangularCompletion

namespace Vertical.Witness
variable {v : Vertical d} (w : v.Witness)


theorem covers {b a : V} {B : Submodule ℂ V} {S : Submodule ℂ (Words 40)}
    (m : a ∈ B) (n : w.component b a ≠ 0) (l : ∀ x ∈ B, w.values x ∈ S) :
    B ≤ S.map (read r b) := by
  have e (x) (k : x ∈ B) (q : w.component b x ≠ 0) : x ∈ S.map (read r b) :=
    ((S.map (read r b)).smul_mem_iff (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) q)).mp
      ⟨_,l _ k,w.read_values b x⟩
  intro x k
  by_cases q : w.component b x = 0
  · have h := (S.map (read r b)).sub_mem (e (x+a) (B.add_mem k m)
      (by rw [map_add,q,zero_add];exact n)) (e _ m n)
    rwa [add_sub_cancel_right] at h
  exact e x k q

theorem lower (p : d.Intact) (g : r.BroadColumns) {S : Submodule ℂ (Words 40)}
    (l : ∀ a, w.values a ∈ S) : 6 ≤ finrank ℂ S := by
  obtain ⟨b,a,n⟩ := w.component_ne
  have e : S.map (read r b) = ⊤ :=
    top_unique (w.covers (Submodule.mem_top (x := a)) n (fun x _ => l x))
  have h : 2 ≤ finrank ℂ (S ⊓ LinearMap.ker (read r b) : Submodule ℂ (Words 40)) := by
    by_contra! k
    apply w.not_thin p g n
    refine ⟨_,Nat.le_of_lt_succ k,fun x m => ⟨l _,LinearMap.mem_ker.mpr ?_⟩⟩
    rw [w.read_values,LinearMap.mem_ker.mp m,mul_zero,zero_smul]
  have j := Twv.balance S (read r b)
  rw [e,finrank_top,dimV] at j
  exact (show ∀ i j : ℕ, 2 ≤ i → 4+i=j → 6 ≤ j by intros;omega) _ _ h j

theorem upper (p : d.Intact) : finrank ℂ (native r v.flat) ≤ 6 :=
  (show ∀ i j : ℕ, i+2=j → j≤8 → i≤6 by intros;omega) _ _
    (native_dim v.anchors d.two) (v.eight p)

include w in
theorem six (p : d.Intact) (g : r.BroadColumns) : finrank ℂ (native r v.flat) = 6 :=
  le_antisymm (upper p) (w.lower p g (w.inside p))

theorem fill (p : d.Intact) (g : r.BroadColumns) {S : Submodule ℂ (Words 40)}
    (l : ∀ a, w.values a ∈ S) : native r v.flat ≤ S := by
  have e := w.lower p g (S := native r v.flat ⊓ S) (fun a => ⟨w.inside p a,l a⟩)
  exact (Submodule.eq_of_le_of_finrank_le inf_le_left ((upper p).trans e)).ge.trans inf_le_right

end Vertical.Witness
end Rank41.Ten

#print axioms Rank41.Ten.Vertical.Witness.lower
#print axioms Rank41.Ten.Vertical.Witness.six
#print axioms Rank41.Ten.Vertical.Witness.fill
