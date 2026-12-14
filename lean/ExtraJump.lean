import ExtraPay

/-! # Excluding jumps under the one-relation estimate -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter

open Poles
variable {r : Radial 40} {s : Split r} {b : V} {B : r.pairSpace} {J : Finset (Fin 40)}


open Minor
variable {z : V} {C : r.pairSpace}

theorem joint_off (h : s.k ∈ joint r b B C) : Disjoint s.block (batch r B C) := by
  obtain ⟨_,⟨x,rfl⟩,_,⟨y,rfl⟩,e⟩ := Submodule.mem_sup.mp h
  apply Finset.disjoint_left.mpr
  intro i hi j
  apply (s.in_block i).mp hi
  obtain ⟨m,n⟩ := Finset.mem_inter.mp j
  rw [← e,Pi.add_apply,shot_apply,shot_apply,send_apply,send_apply,
    (missed_iff.mp m).1,(missed_iff.mp n).1,mul_zero,mul_zero,add_zero]

theorem Guarded.clash (g : Guarded r s b z) (near : Near r b)
    (m : B ∈ r.onPlane b) (k : C ∈ r.onPlane b)
    (f : LinearPencil.Free (r.shot b B) (r.shot b C)) : False := by
  let J := batch r B C
  let d := finrank ℂ (joint r b B C)
  let l := finrank ℂ (gaps r b B C)
  have low : 7 ≤ d := by
    have t := LinearPencil.growth f (U := ⊤) (W := joint r b B C)
      (by rw [finrank_top,dimT]; decide) (fun x _ => Submodule.mem_sup_left ⟨x,rfl⟩)
      (fun x _ => Submodule.mem_sup_right ⟨x,rfl⟩)
    rwa [finrank_top,dimT] at t
  have a : d ≤ 7 → 10 ≤ l := fun t => price_raw g.trial.g.cov f 5 (by change d + 5 ≤ 12; omega)
  have u : d ≤ 8 → 6 ≤ l := fun t => price_raw g.trial.g.cov f 4 (by change d + 4 ≤ 12; omega)
  have v : d ≤ 9 → 3 ≤ l := fun t => price_raw g.trial.g.cov f 3 (by change d + 3 ≤ 12; omega)
  by_cases h : s.k ∈ joint r b B C
  · have sub : J ⊆ batch r B C := Finset.Subset.refl _
    have tc : d + finrank ℂ ((r.thin b).map (visiblePart r J)) ≤ 9 :=
      (cap g.trial g.free m k sub).1
    have t : l ≤ 1 + charge r b J := cost_one near
    obtain ⟨q,w,y⟩ := g.off_charge (live_sub sub) (joint_off h)
    change d + finrank ℂ ((r.thin b).map (visiblePart r (batch r B C))) ≤ 9 at tc
    unfold J at t
    have co : finrank ℂ ((r.thin b).map (visiblePart r (batch r B C))) ≤ 2 → charge r b (batch r B C) ≤ 8 := q
    have co1 : finrank ℂ ((r.thin b).map (visiblePart r (batch r B C))) ≤ 1 → charge r b (batch r B C) ≤ 4 := w
    have co2 : finrank ℂ ((r.thin b).map (visiblePart r (batch r B C))) = 0 → charge r b (batch r B C) = 0 := y
    omega
  let I := J \ s.block
  have sub : I ⊆ batch r B C := Finset.sdiff_subset
  have off : Disjoint s.block I := Finset.disjoint_left.mpr (fun _ h k => (Finset.mem_sdiff.mp k).2 h)
  have tc : d + finrank ℂ ((r.thin b).map (visiblePart r I)) ≤ 8 :=
    (cap g.trial g.free m k sub).2 off h
  have t : l ≤ 1 + (charge r b I + charge r b s.block) :=
    charge_bound near (by
      intro i hi
      by_cases w : i ∈ s.block
      · exact Finset.mem_union_right _ w
      exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hi,w⟩))
  obtain ⟨_,w,y⟩ := g.off_charge (live_sub sub) off
  have cc : charge r b s.block ≤ 3 := in_group g.trial (Finset.Subset.refl _)
  omega

end Rank41.Extra

#print axioms Rank41.Extra.Guarded.clash
