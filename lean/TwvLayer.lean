import TwvNoNull

/-! # The correction generated on the flat kernel -/

noncomputable section
namespace Rank41.Twv
open Module Matrix Rank41.Incidence Rank41.Radial
variable {n : ℕ} {r : Radial n}


theorem balance {X Y : Type} [AddCommMonoid X] [Module ℂ X] [Module.Finite ℂ X]
    [AddCommMonoid Y] [Module ℂ Y] (S : Submodule ℂ X) (f : X →ₗ[ℂ] Y) :
    finrank ℂ (S.map f) + finrank ℂ (S ⊓ LinearMap.ker f : Submodule ℂ X) =
      finrank ℂ S := by
  let _ := Module.addCommMonoidToAddCommGroup ℂ (M := X)
  let _ := Module.addCommMonoidToAddCommGroup ℂ (M := Y)
  have eq : S.map f = LinearMap.range (f.domRestrict S) := by
    ext v
    constructor
    · rintro ⟨x,hx,rfl⟩; exact ⟨⟨x,hx⟩,rfl⟩
    · rintro ⟨x,rfl⟩; exact ⟨x.val,x.property,rfl⟩
  rw [eq]
  exact restrict_count S f

theorem cancel_scalar {X : Type} [AddCommMonoid X] [Module ℂ X] (s : X) :
    s + (-1 : ℂ) • s = 0 := by
  exact (congrArg (· + (-1 : ℂ) • s) (one_smul ℂ s).symm).trans
    (by rw [← add_smul,add_neg_cancel,zero_smul])

theorem sum_scalar {X : Type} [AddCommMonoid X] [Module ℂ X] (s t : X) :
    (s + (-1 : ℂ) • t) + t = s := by
  rw [add_assoc,add_comm _ t,cancel_scalar,add_zero]

namespace Frame
variable (t : Frame r)

def live : Submodule ℂ Bil :=
  Submodule.span ℂ {w | ∃ (u : r.pairSpace) (c : V), t.res u = 0 ∧ t.res (t.A c u) = w}

def piece : Submodule ℂ r.pairSpace := t.live.comap t.res

theorem gen {u : r.pairSpace} (h : t.res u = 0) (c : V) : t.res (t.A c u) ∈ t.live :=
  Submodule.subset_span ⟨u,c,h,rfl⟩

theorem live_le : t.live ≤ LinearMap.range t.res := by
  apply Submodule.span_le.mpr
  rintro _ ⟨u,c,_,rfl⟩
  exact ⟨_,rfl⟩

theorem piece_iff (u : r.pairSpace) : u ∈ t.piece ↔ t.res u ∈ t.live := Iff.rfl

theorem piece_le : LinearMap.ker t.res ≤ t.piece := by
  intro u h
  rw [t.piece_iff,LinearMap.mem_ker.mp h]
  exact t.live.zero_mem

theorem piece_map : t.piece.map t.res = t.live := by
  apply le_antisymm
  · rintro _ ⟨u,h,rfl⟩
    exact h
  intro w h
  obtain ⟨u,rfl⟩ := t.live_le h
  exact ⟨u,h,rfl⟩

theorem dim_piece :
    finrank ℂ t.live + finrank ℂ (LinearMap.ker t.res) = finrank ℂ t.piece := by
  have h := balance t.piece t.res
  rwa [t.piece_map,inf_eq_right.mpr t.piece_le] at h

theorem stable_iff : t.Stable ↔ t.live = ⊥ := by
  constructor
  · intro h
    apply bot_unique
    apply Submodule.span_le.mpr
    rintro _ ⟨u,c,z,rfl⟩
    exact h u z c
  intro e u z c
  have h := t.gen z c
  rwa [e,Submodule.mem_bot] at h

end Frame

end Rank41.Twv

#print axioms Rank41.Twv.balance
#print axioms Rank41.Twv.Frame.dim_piece
#print axioms Rank41.Twv.Frame.stable_iff
