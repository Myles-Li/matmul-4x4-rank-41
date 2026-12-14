import LiftPairTest

/-! # The twelve-dimensional first projection and the remaining two dimensions -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r} {d : Chart t} (m : Model d)


variable {Z : Tensor 40}

namespace Model

theorem captures (p : d.Regular Z) : Captures t m.firstImage := by
  intro T a M b h
  obtain ⟨U,k⟩ := d.first_surj p.one a
  let M' : firstSlot r := ⟨M,b⟩
  have u (c) : restrictRows r U M' c ∈ muted t d.j := by
    rw [restrict_at]
    have v := d.second_iff.mp k
    refine ⟨((t.pool_iff _).mp v.2.1).2 _,?_⟩
    have e := v.2.2 (vecMul c M)
    rw [h,map_zero,zero_add] at e
    exact e
  obtain ⟨N,j⟩ := p.fill u
  exact m.correct k p.cut_mem (M := M') (N := N) h
    (fun c => (restrict_at _ _ _ _).symm.trans (j c))

theorem remaining (p : d.Regular Z) :
    finrank ℂ (m.physical ⊓ LinearMap.ker (LinearMap.fst ℂ Mat4 Mat4) :
      Submodule ℂ (Mat4 × Mat4)) ≤ 2 := by
  have a := d.twelve (m.captures p)
  have b := balance m.physical (LinearMap.fst ℂ Mat4 Mat4)
  have c := m.ceiling
  unfold firstImage at a
  omega

end Model

def blockValues (r : Radial 40) (T : Tensor 40) :=
  (zeroRows r T).map ((blockMap r T).domRestrict (firstSlot r))

theorem Chart.Regular.two_blocks (p : d.Regular Z) : finrank ℂ (blockValues r Z) ≤ 2 := by
  obtain ⟨m⟩ := d.model
  have h : blockValues r Z ≤
      (m.physical ⊓ LinearMap.ker (LinearMap.fst ℂ Mat4 Mat4)).map
        (LinearMap.snd ℂ Mat4 Mat4) := by
    rintro _ ⟨M,l,rfl⟩
    refine ⟨_,⟨m.contains (d.vertical p.cut_mem) M.property (fun _ => rfl)
      (zeroRows_iff.mp l),?_⟩,rfl⟩
    change blocks r.F M.val 0 = 0
    ext i j
    exact congrFun (map_zero (readAt r.F M.val)) j
  exact (Submodule.finrank_mono h).trans ((Submodule.finrank_map_le _ _).trans (m.remaining p))

end Rank41.Ten

#print axioms Rank41.Ten.Model.captures
#print axioms Rank41.Ten.Chart.Regular.two_blocks
