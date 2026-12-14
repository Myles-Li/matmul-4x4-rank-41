import QuintFixed

/-! # The linear action on the two anchor evaluations -/

noncomputable section
namespace Rank41.Radial.Quint
open Module Matrix Rank41.Incidence Restriction Pencil
open CoefficientRankSum RectangularCompletion

variable {r s : Radial 40}

open Twv


abbrev Duo := ℂ × ℂ

def responses (r : Radial 40) (x z : V) : Duo :=
  (r.A (vecMulVec x z),r.N (vecMulVec x z))

def pencil (r : Radial 40) (l : Duo →ₗ[ℂ] ℂ) := entries (l.comp (r.A.prod r.N))

theorem pencil_eq (r : Radial 40) (l : Duo →ₗ[ℂ] ℂ) (x z : V) :
    (pencil r l).transpose *ᵥ x ⬝ᵥ z = l (responses r x z) :=
  (read_outer' (l.comp (r.A.prod r.N)) x z).symm

variable {h k : V}

def Acts (r : Radial 40) (h k : V) (L : End ℂ Duo) :=
  ∀ x : center r h k, ∀ z, L (responses r x.val.1 z) = responses r x.val.2 z

namespace Five
variable (a : Five r s h k)
include a

theorem pencil_rank {l : Duo →ₗ[ℂ] ℂ} (n : l ≠ 0) : 2 ≤ (pencil r l).rank := by
  by_contra! m
  have j : pencil r l ∈ orthMat (firstSlot r) := by
    apply (orthMat_iff _ _).mpr
    intro M e
    rw [pencil,pairing_entries,LinearMap.comp_apply,show r.A.prod r.N M = 0 from e,map_zero]
  have z := first_clean a.chosen.eligible j (Nat.le_of_lt_succ m)
  have p : l.comp (r.A.prod r.N) = 0 := entries_inj (z.trans (map_zero entries).symm)
  apply n
  obtain ⟨u,v,q⟩ := a.front.row
  apply LinearMap.ext
  intro c
  obtain ⟨b,t⟩ := q.onto c
  rw [← t]
  exact LinearMap.congr_fun p (vecMulVec r.x b)

theorem acts : ∃ L, Acts r h k L := by
  let G := sample r h k r.y
  let f := (LinearMap.fst ℂ Duo Duo).comp G
  let g := (LinearMap.snd ℂ Duo Duo).comp G
  have onto : Function.Surjective f := by
    intro c
    obtain ⟨u,v,q⟩ := a.front.row
    obtain ⟨z,b⟩ := q.onto c
    obtain ⟨x,t⟩ := a.fixed z (show sample r h k z a.point ∈ LinearMap.range (sample r h k z)
      from ⟨_,rfl⟩)
    exact ⟨x,(congrArg Prod.fst t).trans b⟩
  have high : rk G ≤ rk f := by
    rw [rk,rk,LinearMap.range_eq_top.mpr onto,finrank_top,finrank_prod,finrank_self]
    exact a.rank_bound
  obtain ⟨L,t⟩ := Extn.factor_ker f g (fun x e => congrArg Prod.snd
    (Minor.cancel G (LinearMap.fst ℂ Duo Duo) high _ e))
  refine ⟨L,fun x z => ?_⟩
  obtain ⟨y,j⟩ := a.fixed z (show sample r h k z x ∈ LinearMap.range (sample r h k z)
    from ⟨_,rfl⟩)
  change L (sample r h k z x).1 = (sample r h k z x).2
  rw [← j]
  exact (t y).symm

theorem not_scalar {L : End ℂ Duo} (d : Acts r h k L) (t : ℂ)
    (e : ∀ w, L w = t • w) : False := by
  have q := d a.point
  have b : r.p - t • r.x = 0 := by
    apply r.broad_null a.broad
    intro z
    have j : t • responses r r.x z = responses r r.p z := (e _).symm.trans (q z)
    rw [sub_vecMulVec,smul_vecMulVec,map_sub,map_sub,map_smul,map_smul]
    exact ⟨sub_eq_zero.mpr (congrArg Prod.fst j).symm,sub_eq_zero.mpr (congrArg Prod.snd j).symm⟩
  exact r.pure.qp (by rw [sub_eq_zero.mp b,map_smul,r.pure.qx,smul_zero])

end Five

end Rank41.Radial.Quint

#print axioms Rank41.Radial.Quint.Five.pencil_rank
#print axioms Rank41.Radial.Quint.Five.acts
#print axioms Rank41.Radial.Quint.Five.not_scalar
