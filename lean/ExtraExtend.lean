import ExtraRow
import ExtnGeneric

/-! # Simultaneous extension to all surface directions -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter


theorem row_add (u v : V) (c : ℂ) : colOuter (u + c • v) = colOuter u + c • colOuter v := by
  apply LinearMap.ext
  intro x
  exact (vecMulVec_add x u (c • v)).trans (by rw [vecMulVec_smul]; rfl)

theorem specialize_row (L M : Operator) {v : V} (good : Adjust M v)
    (h : ∀ᶠ t : ℂ in cofinite, ∃ u, Adjust (L + t • M) u) :
    ∃ u, Adjust L u := by
  obtain ⟨a,w,e⟩ := h.exists
  let u := w - a • v
  let F := L - colOuter u
  let G := M - colOuter v
  have k := Cub.eventual_rank F G 1 0
  obtain ⟨t,⟨z,p⟩,q⟩ := (h.and k).exists
  have r : Adjust (L + a • M + (t-a) • M) z := by
    rw [add_assoc,← add_smul,add_sub_cancel]
    exact p
  have m : z = u + t • v := by
    rw [compare e good r,sub_smul]
    unfold u
    abel
  rw [one_smul,zero_smul,add_zero] at q
  unfold Adjust at p
  rw [m,row_add] at p
  have eq : F + t • G = L + t • M - (colOuter u + t • colOuter v) := by
    unfold F G
    rw [smul_sub]
    abel
  rw [eq] at q
  exact ⟨u,small_of_dim (q.trans p.dim)⟩

theorem extend_row (K : V →ₗ[ℂ] Operator) {P : V → Prop} (g : General P)
    (h : ∀ b, P b → ∃ u, Adjust (K b) u) :
    ∃ U : V →ₗ[ℂ] V, ∀ b, Adjust (K b) (U b) := by
  obtain ⟨b,hb⟩ := g.1
  obtain ⟨v,hv⟩ := h b hb
  have all (a : V) : ∃ u, Adjust (K a) u := by
    apply specialize_row _ _ hv
    filter_upwards [general_plus g hb a] with t ht
    rw [← map_smul,← map_add]
    exact h _ ht
  choose f k using all
  have lin (a b : V) (t : ℂ) : f (a + t • b) = f a + t • f b :=
    compare (k a) (k b) (by rw [← map_smul,← map_add]; exact k _)
  have zero : f 0 = 0 := by
    have m := lin 0 0 1
    simpa using m
  exact ⟨⟨⟨f,fun a b => by simpa using lin a b 1⟩,fun t b => by simpa [zero] using lin 0 b t⟩,k⟩

end Rank41.Extra

#print axioms Rank41.Extra.extend_row
