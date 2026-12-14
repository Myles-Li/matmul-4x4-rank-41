import SweepPencil

/-! # A plane of the family through every point of a good hyperplane -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r} (d : Chart t)


namespace Chart

def plane (x : TenSpace) := ann (LinearMap.ker (d.family x))

theorem plane_iff (x : TenSpace) (u : V) :
    u ∈ d.plane x ↔ ∀ c, d.term x c = 0 → u ⬝ᵥ c = 0 := by
  rw [plane,ann_iff]
  have e (c : V) : c ∈ LinearMap.ker (d.family x) ↔ d.term x c = 0 := by
    rw [LinearMap.mem_ker,← d.row_family]
    exact ⟨fun k => by rw [k,map_zero],fun k => d.row_inj (k.trans (map_zero _).symm)⟩
  simp only [e]

variable {d} {b : V}

theorem Good.through (g : d.Good b) {a : V} (v : a ∈ perp b) (n : a ≠ 0) :
    ∃ x, d.term x b = 0 ∧ finrank ℂ (d.plane x) = 2 ∧ a ∈ d.plane x := by
  obtain ⟨u,j⟩ := normalized_dot g.nz
  have l : b ∉ perp u := by
    intro h
    have k : u ⬝ᵥ b = 0 := h
    rw [dotProduct_comm,j] at k
    exact one_ne_zero k
  let S := perp a ⊓ perp u
  have h : 2 ≤ finrank ℂ S := by
    have k := balance (perp a) (dotLeft u)
    have s := ((perp a).map (dotLeft u)).finrank_le
    rw [perp_dim n] at k
    rw [finrank_self] at s
    change 2 ≤ finrank ℂ (perp a ⊓ LinearMap.ker (dotLeft u) : Submodule ℂ V)
    exact (show ∀ i j : ℕ, i+j=3 → i≤1 → 2≤j by intros;omega) _ _ k s
  obtain ⟨c,p,w,x,nx,e,f⟩ := g.singular h
  let K := LinearMap.ker (d.family x)
  have k : finrank ℂ K ≤ 2 := by
    have z := (d.family x).finrank_range_add_finrank_ker
    rw [dimV] at z
    have y := g.local_rank x e nx
    unfold rk at y
    unfold K
    omega
  have a' : b ∈ perp a := (dotProduct_comm _ _).trans (show b ⬝ᵥ a = 0 from v)
  have s : 2 ≤ finrank ℂ (K ⊓ perp a : Submodule ℂ V) := by
    by_contra! z
    have y := Seven.line_comparison (Nat.le_of_lt_succ z)
      (show c ∈ K ⊓ perp a from ⟨f,p.1⟩) w (show c ∈ perp u from p.2)
    exact l (y ⟨e,a'⟩)
  have eq : K ⊓ perp a = K := Submodule.eq_of_le_of_finrank_le inf_le_left (k.trans s)
  have t := ann_dim K
  have q : 2 ≤ finrank ℂ K := s.trans (Submodule.finrank_mono inf_le_left)
  exact ⟨x,by rw [← d.row_family,e,map_zero],show finrank ℂ (ann K) = 2 by omega,
    ann_iff.mpr (fun _ m => (inf_eq_left.mp eq) m)⟩

end Chart

end Rank41.Ten

#print axioms Rank41.Ten.Chart.Good.through
