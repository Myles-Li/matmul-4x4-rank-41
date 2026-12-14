import TwvDiagonal

/-! # Subtracting the seed to obtain a one-column compatible tensor -/

noncomputable section
namespace Rank41.Twv
open Module Matrix Rank41.Incidence Rank41.Radial
variable {n : ℕ} {r : Radial n}


theorem rowTerm_exists {s : Datum n} {T : Tensor n}
    (h : ∀ c, ∃ a : ℂ, T c = a • s) : ∃ z, T = rowTerm z s := by
  choose f hf using h
  let z : V := fun i => f (Pi.single i 1)
  refine ⟨z,LinearMap.ext ?_⟩
  intro c
  have e := congrArg T (coord_sum c)
  rw [map_sum] at e
  rw [rowTerm_eq,← e,dotProduct,Finset.sum_smul]
  exact Finset.sum_congr rfl (fun i _ => by rw [map_smul,hf,smul_smul])

namespace Frame
variable (t : Frame r)

theorem collapse (two : r.I.card = 2) (s : ¬ r.HasPair) (w : Wide r.F r.y)
    (k : finrank ℂ (LinearMap.ker t.res) = 2) (nst : ¬ t.Stable)
    {u : r.pairSpace} (nu : u ≠ 0) (hu : u ∈ t.nullRows) :
    ∃ z : V, z ≠ 0 ∧ Compatible r.F r.i r.j (rowTerm z (t.base u)) := by
  obtain ⟨c,n⟩ := t.nonzero_diag s k nst nu hu
  have flat := (t.null_iff u).mp hu
  have span := split_two k (t.null_le hu) nu
    (show t.A c u ∈ LinearMap.ker t.res from flat c) (t.res.comp (t.A c)) (flat c) n
  obtain ⟨T,l,y,_,f⟩ := t.normal_lift two w flat
  obtain ⟨v,hv,ve⟩ := f c
  obtain ⟨a,b,kb⟩ := span v hv
  let S := T + (-b) • t.field u
  have ok : Compatible r.F r.i r.j S :=
    (system _ _ _).add_mem l ((system _ _ _).smul_mem _ (t.field_ok two u))
  have atC : S c = a • t.base u := by
    change T c + (-b) • t.field u c = _
    rw [← ve,kb,map_add,map_smul,map_smul,t.field_eq,add_assoc,← add_smul,
      add_neg_cancel,zero_smul,add_zero]
  have h (d : V) : ∃ e : ℂ, S d = e • t.base u := by
    obtain ⟨x,hx,xe⟩ := f d
    let g := x + (-b) • t.A d u
    have e : t.base g = S d := by
      change t.base (x + (-b) • t.A d u) = T d + (-b) • t.field u d
      rw [t.field_eq,map_add,map_smul,xe]
    have j : g ∈ LinearMap.ker t.res :=
      (LinearMap.ker t.res).add_mem hx ((LinearMap.ker t.res).smul_mem _ (flat d))
    obtain ⟨i,m,gm⟩ := span g j
    have q := ok.switch d c
    rw [atC,← e,pulse_base,map_smul,pulse_base,flat,smul_zero,gm,map_add,map_smul,
      map_smul,map_add,map_smul,map_smul,flat,smul_zero,zero_add] at q
    have mz := (smul_eq_zero.mp q).resolve_right n
    exact ⟨i,by rw [← e,gm,mz,zero_smul,add_zero,map_smul]⟩
  obtain ⟨z,hz⟩ := rowTerm_exists h
  refine ⟨z,?_,by rwa [← hz]⟩
  intro e
  have sy : S r.y = t.base u := by
    change T r.y + (-b) • t.field u r.y = _
    rw [y,t.field_y,smul_zero,add_zero]
  rw [hz,e,rowTerm_eq,dotProduct_zero,zero_smul] at sy
  exact nu (t.base_inj (sy.symm.trans (map_zero _).symm))

end Frame

end Rank41.Twv

#print axioms Rank41.Twv.rowTerm_exists
#print axioms Rank41.Twv.Frame.collapse
