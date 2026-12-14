import ExtraCost

/-! # Visibility on a saturated set of second readings -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter

open Poles
variable {r : Radial 40} {s : Split r} {b : V} {B : r.pairSpace} {J : Finset (Fin 40)}


open Minor

def reaches (J : Finset (Fin 40)) (W : Submodule ℂ (↥J → ℂ)) :=
  ∀ i : ↥J, ∃ w ∈ W, w i ≠ 0

theorem reach_all (J : Finset (Fin 40)) :
    reaches J (LinearMap.range (whole r.F J)) := by
  intro i
  by_contra! h
  exact never_zero r i (LinearMap.ext fun x => h _ ⟨x,rfl⟩)

theorem compare_rank {d : ℕ} (count : FitSize J.card d) (p : Point r s b)
    (m : B ∈ r.onPlane b) (nb : B ≠ 0) (two : r.I.card = 2)
    (live : Disjoint r.I J) (off : Disjoint s.block J)
    (small : rk (whole r.F J) ≤ 4) {W : Submodule ℂ (↥J → ℂ)}
    (sparse : finrank ℂ W ≤ d) (all : reaches J W)
    (incl : ∀ x, whole r.F J (s.H b B x) ∈ W) :
    rk (incident r J b) ≤ d := by
  let L := LinearMap.pi fun i : ↥J => (r.F.left i r.X) • (LinearMap.proj i : (↥J → ℂ) →ₗ[ℂ] ℂ)
  have hit : LinearMap.range (sector r J b B) ≤ W.map L := by
    rintro _ ⟨x,rfl⟩
    refine ⟨_,incl x,?_⟩
    funext i
    change send r.F r.X (s.H b B x) i = r.shot b B x i
    have e := congrFun (s.H_eq p.g m x) i.val
    have z : s.k i = 0 := not_ne_iff.mp (fun n =>
      Finset.disjoint_left.mp off ((s.in_block i).mpr n) i.property)
    rwa [Pi.add_apply,Pi.smul_apply,z,smul_zero,add_zero] at e
  have a := (Submodule.finrank_map_le L W).trans sparse
  have t := space_cost d count p m nb two live small
  have e := Submodule.eq_of_le_of_finrank_le hit (a.trans t)
  have seen (i : ↥J) : r.F.right i B.val ≠ 0 := by
    intro z
    obtain ⟨w,hw,nw⟩ := all i
    obtain ⟨x,hx⟩ := e.ge (show L w ∈ W.map L from ⟨_,hw,rfl⟩)
    apply mul_ne_zero (r.active_nonzero i (Finset.disjoint_right.mp live i.property)) nw
    change L w i = 0
    rw [← hx]
    change r.shot b B x i = 0
    rw [shot_apply,send_apply,z,mul_zero]
  apply le_trans _ ((Submodule.finrank_mono hit).trans a)
  apply rk_mono
  intro x hx
  funext i
  exact (mul_eq_zero.mp (show r.F.left i (r.panel b x) * r.F.right i B.val = 0
    from congrFun hx i)).resolve_right (seen i)

end Rank41.Extra

#print axioms Rank41.Extra.compare_rank
