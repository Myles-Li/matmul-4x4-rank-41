import SevenAvoid

/-! # Rank-two supports outside prescribed subspaces -/

noncomputable section
namespace Rank41.Seven
open Module Matrix Rank41.Incidence Rank41.Radial
open Pencil Restriction Twv

variable {C : Submodule ℂ (End ℂ V)} {y : V}

variable {ι : Type} [Finite ι]

theorem Net.thin (g : Net C y) {D : Submodule ℂ V} (n : ¬ perp y ≤ D) :
    finrank ℂ (localSpace C y ⊓ supportedIn D : Submodule ℂ (End ℂ V)) ≤ 1 := by
  let E := perp y ⊓ D
  have u : E < perp y := lt_of_le_not_ge inf_le_left (fun p => n (p.trans inf_le_right))
  have k := Submodule.finrank_lt_finrank_of_lt u
  rw [perp_dim g.ny] at k
  have a : ∀ T ∈ localSpace C y ⊓ supportedIn D, LinearMap.range T ≤ E :=
    fun _ h => le_inf (g.inside h.1) h.2
  by_cases p : E = ⊥
  · have v : localSpace C y ⊓ supportedIn D = ⊥ :=
      bot_unique fun T h => LinearMap.range_eq_bot.mp (bot_unique ((a T h).trans p.le))
    rw [v,finrank_bot];decide
  apply support_line (S := localSpace C y ⊓ supportedIn D) (positive_sub p) (fun _ h => g.sym _ h.1.1) a
  exact fun T h b => (Nat.le_of_lt_succ k).trans (g.avoids _ h.1.1 b h.1.2)

theorem Net.choose_plane (g : Net C y) (D : ι → Submodule ℂ V)
    (h : ∀ i, ¬ perp y ≤ D i) :
    ∃ T ∈ localSpace C y, rk T = 2 ∧ ∀ i, ¬ LinearMap.range T ≤ D i := by
  obtain ⟨W,l,a,b⟩ := miss_lines _ g.local_dim
    (fun i => localSpace C y ⊓ supportedIn (D i)) (fun i => g.thin (h i))
  have u : ¬ ∀ T ∈ W, T ≠ 0 → finrank ℂ (perp y) ≤ rk T := by
    intro z
    have e := support_line (show 0 < finrank ℂ (perp y) by rw [perp_dim g.ny];decide)
      (S := W) (fun _ q => g.sym _ (l q).1) (fun _ q => g.inside (l q)) z
    omega
  push Not at u
  obtain ⟨T,k,n,v⟩ := u
  rw [perp_dim g.ny] at v
  exact ⟨T,l k,le_antisymm (Nat.le_of_lt_succ v) (g.avoids _ (l k).1 n (l k).2),
    fun i j => n (b i T k ⟨l k,j⟩)⟩

end Rank41.Seven

#print axioms Rank41.Seven.Net.choose_plane
