import TrioPivots

/-! # Exclusion of the independent case by the last two pivot pairs -/

noncomputable section
namespace Rank41.Radial.Quint
open Module Matrix Rank41.Incidence Restriction Pencil
open CoefficientRankSum RectangularCompletion Twv

variable {r s : Radial 40} {h k : V}

namespace Trio
variable (a : Trio r s h k)


include a in
theorem impossible (p : Augmented r.F r.y) (o : Outside (tripleWalls r.F) r.y) : False := by
  obtain ⟨d,_,n⟩ := a.only p
  obtain ⟨l,v,m⟩ := a.kills p (by omega)
  obtain ⟨i,u,j,w,b,g,t,e,f,P,Q⟩ := a.adjacent p o v
  let I : Finset Index := {i,j}
  let J : Finset Index := {i,b}
  have r : I ⊆ a.otherSet := Finset.insert_subset u (Finset.singleton_subset_iff.mpr w)
  have s : J ⊆ a.otherSet := Finset.insert_subset u (Finset.singleton_subset_iff.mpr g)
  have y : (I ∪ J).card = 3 := by simp [I,J,t,e,f]
  have k : I ∩ J = {i} := by
    ext x
    simp only [I,J,Finset.mem_inter,Finset.mem_insert,Finset.mem_singleton]
    exact ⟨fun h => h.1.resolve_right (fun a => f (a.symm.trans
      (h.2.resolve_left (fun q => t (q.symm.trans a))))),fun h => ⟨.inl h,.inl h⟩⟩
  have x := (a.lower p (by omega) m r P).1
  have z := (a.lower p (by omega) m s Q).1
  rw [show I.card = 2 from Finset.card_pair t,n] at x
  rw [show J.card = 2 from Finset.card_pair e,n] at z
  have h := a.submodular I J
  rw [k] at h
  obtain ⟨c,u₁,u₂⟩ := a.upper (Finset.singleton_subset_iff.mpr u)
  obtain ⟨b,v₁,v₂⟩ := a.upper (Finset.union_subset r s)
  rw [d,n,Finset.card_singleton] at u₂
  rw [d,n,y] at v₂
  have low := u₁.2.1
  have high := v₁.1.2.2.1
  omega

end Trio

end Rank41.Radial.Quint

#print axioms Rank41.Radial.Quint.Trio.impossible
