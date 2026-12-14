import TwvHits
import TwvPost

/-! # Loss after a row evaluation in the mixed products -/

noncomputable section
namespace Rank41.Twv
open Module Matrix Rank41.Incidence Rank41.Radial



def evalMix (x : V) : ArraySpace →ₗ[ℂ] Mat4 := LinearMap.applyₗ x

abbrev probeMix (L : Submodule ℂ Mat4) (R : Submodule ℂ PlaneRows)
    (C D : Mat4) (x : V) : mixed L R C D →ₗ[ℂ] Mat4 :=
  (evalMix x).domRestrict (mixed L R C D)

variable {L : Submodule ℂ Mat4} {R : Submodule ℂ PlaneRows} {C D : Mat4} {x : V}

theorem in_probe {s : PlaneRows} (hs : s ∈ R) (L : Submodule ℂ Mat4) (C D : Mat4) (x : V) :
    L.map (post ((hit x s).1 • C + (hit x s).2 • D)) ≤ LinearMap.range (probeMix L R C D x) := by
  rintro _ ⟨M,hM,rfl⟩
  refine ⟨⟨_,mixed_mem hM hs C D⟩,?_⟩
  change tile C D M s x = M * _
  rw [tile_eq,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_smul]

theorem full_probe (h : Function.Surjective ((hit x).domRestrict R))
    (L : Submodule ℂ Mat4) (C D : Mat4) :
    finrank ℂ (panel L C D) ≤ finrank ℂ (LinearMap.range (probeMix L R C D x)) := by
  obtain ⟨a,ha⟩ := h (1,0)
  obtain ⟨b,hb⟩ := h (0,1)
  have e := in_probe a.property L C D x
  have f := in_probe b.property L C D x
  rw [show hit x a.val = _ from ha] at e
  rw [show hit x b.val = _ from hb] at f
  simp only [one_smul,zero_smul,zero_add,add_zero] at e f
  exact Submodule.finrank_mono (sup_le e f)

def StrongPencil (C D : Mat4) :=
  ∀ a b : ℂ, a ≠ 0 ∨ b ≠ 0 → 3 ≤ (a • C + b • D).rank

theorem active_probe (h : 0 < rk ((hit x).domRestrict R))
    (L : Submodule ℂ Mat4) (p : StrongPencil C D) :
    finrank ℂ L ≤ finrank ℂ (LinearMap.range (probeMix L R C D x)) + 4 := by
  have ne : LinearMap.range ((hit x).domRestrict R) ≠ ⊥ := by
    intro e
    unfold rk at h
    rw [e,finrank_bot] at h
    contradiction
  obtain ⟨_,⟨s,rfl⟩,nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
  have a := p (hit x s.val).1 (hit x s.val).2
    (by by_contra! z; exact nz (Prod.ext z.1 z.2))
  exact (post_lower L a).trans (Nat.add_le_add
    (Submodule.finrank_mono (in_probe s.property L C D x)) le_rfl)

theorem mixed_drop (L : Submodule ℂ Mat4) (R : Submodule ℂ PlaneRows)
    (C D : Mat4) (x : V) :
    finrank ℂ (LinearMap.range (probeMix L R C D x)) + finrank ℂ (mixed L (keep R x) C D) ≤
      finrank ℂ (mixed L R C D) := by
  let φ := evalMix x
  have k : mixed L (keep R x) C D ≤ mixed L R C D ⊓ LinearMap.ker φ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨M,hM,s,hs,rfl⟩
    refine ⟨mixed_mem hM hs.1 C D,?_⟩
    change tile C D M s x = 0
    rw [tile_eq,show hit x s = 0 from hs.2]
    simp
  exact (Nat.add_le_add le_rfl (Submodule.finrank_mono k)).trans_eq
    (restrict_count (X := ArraySpace) (Y := Mat4) (mixed L R C D) φ)

end Rank41.Twv

#print axioms Rank41.Twv.full_probe
#print axioms Rank41.Twv.active_probe
#print axioms Rank41.Twv.mixed_drop
