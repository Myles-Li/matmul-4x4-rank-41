import NineCoincidence

/-! # The three-dimensional image of the normalized coefficient map -/

noncomputable section
namespace Rank41.Nine
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv
open CoefficientRankSum RectangularCompletion

variable {r s : Radial 40} {t : Twv.Frame r}


variable (t : Twv.Frame r) {f : TestForm}

theorem base_signal (j : finrank ℂ r.pairSpace = 4)
    (k : finrank ℂ (LinearMap.ker t.res) = 3) (l : finrank ℂ t.live = 1)
    (n : finrank ℂ t.nullRows = 1) (c : t.Closed) (p : Separates t.live f) :
    LinearMap.range ((signal 40 f).comp t.base) = perp r.y := by
  let F := (signal 40 f).comp t.base
  have full : t.piece = ⊤ := Submodule.eq_top_of_finrank_eq
    (by rw [← t.dim_piece,k,l,j])
  have h : LinearMap.ker F ≤ t.nullRows := by
    intro x u
    apply (t.null_iff x).mpr
    intro b
    rw [← pulse_base]
    exact (t.signal_zero c p ((t.base_mem x).mpr (by rw [full];trivial))).mp u b
  have z := (Submodule.finrank_mono h).trans n.le
  have q := F.finrank_range_add_finrank_ker
  rw [j] at q
  change LinearMap.range F = _
  apply Submodule.eq_of_le_of_finrank_le
  · rintro _ ⟨x,rfl⟩
    change r.y ⬝ᵥ signal 40 f (t.base x) = 0
    rw [signal_dot,pulse_base,t.read_y,map_zero,map_zero]
  rw [perp_dim r.g.toFrame.right_ne]
  omega

theorem window_three (a : r.FinalChart s) (j : finrank ℂ r.pairSpace = 4)
    (k : finrank ℂ (LinearMap.ker t.res) = 3) (l : finrank ℂ t.live = 1)
    (n : finrank ℂ t.nullRows = 1) (c : t.Closed) : finrank ℂ (window t s) = 3 := by
  obtain ⟨f,p⟩ := test_exists l
  obtain ⟨b,h⟩ := dot_form s.q
  have y : b ∈ perp r.y := by
    change r.y ⬝ᵥ b = 0
    rw [← h,← a.sx,s.pure.qx]
  obtain ⟨x,e⟩ := (base_signal t j k l n c p).ge y
  have lt : window t s < ⊤ := lt_top_iff_ne_top.mpr (fun g => by
    have w : x ∈ window t s := by rw [g];trivial
    apply s.pure.qp
    rw [h,← e,LinearMap.comp_apply,signal_dot,pulse_base,show t.res (t.A s.p x) = 0 from w,
      map_zero])
  have q := Submodule.finrank_lt_finrank_of_lt lt
  rw [finrank_top,j] at q
  exact le_antisymm (Nat.le_of_lt_succ q) (window_dim t k s)

end Rank41.Nine

#print axioms Rank41.Nine.base_signal
#print axioms Rank41.Nine.window_three
