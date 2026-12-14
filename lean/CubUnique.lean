import CubFinite

/-! # A transverse pencil avoiding the finite exceptional set -/

noncomputable section
namespace Rank41.Cub
open Module Matrix Rank41.Incidence
open CoefficientRankSum RectangularCompletion Restriction Pencil
open scoped Classical

variable {r : Radial 40} {D : Submodule ℂ V}

theorem Context.one (h : Context r) :
    ∃ D : Submodule ℂ V, finrank ℂ D = 2 ∧ D ≤ perp r.y ∧
      ∃ S : Set (Submodule ℂ V), S.Finite ∧ (∀ L ∈ S, finrank ℂ L ≤ 1) ∧
        ∀ z : perp r.y, z ≠ 0 → ¬Function.Injective (r.cut z) →
          z.val ∈ D ∨ ∃ L ∈ S, z.val ∈ L := by
  obtain ⟨D,d,l,u⟩ : ∃ D : Submodule ℂ V, finrank ℂ D = 2 ∧ D ≤ perp r.y ∧
      ∀ H, Component r H → H = D := by
    by_cases k : ∃ D, Component r D
    · obtain ⟨D,m⟩ := k
      exact ⟨D,m.dim,m.inside,fun _ n => n.unique m h⟩
    obtain ⟨D,t,d⟩ := subplane (H := perp r.y) (by rw [perp_dim r.g.toFrame.right_ne]; decide)
    exact ⟨D,d,t,fun H n => (k ⟨H,n⟩).elim⟩
  obtain ⟨S,fs,b,cover⟩ := h.finite
  let K := {L ∈ S | L ≠ D}
  let : Finite ↥K := fs.subset (show K ⊆ S from fun _ a => a.1)
  have a (i : K) := finite_in_plane h (b i.val i.property.1).1 (b i.val i.property.1).2
    (fun q => i.property.2 (u i.val q))
  choose T f p k using a
  refine ⟨D,d,l,⋃ i, T i,Set.finite_iUnion f,?_,?_⟩
  · intro L m
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp m
    exact p i L hi
  intro z nz bad
  obtain ⟨L,m,c⟩ := cover z nz bad
  by_cases v : L = D
  · exact Or.inl (v ▸ c)
  let i : K := ⟨L,m,v⟩
  obtain ⟨J,q,j⟩ := k i z c bad
  exact Or.inr ⟨J,Set.mem_iUnion.mpr ⟨i,q⟩,j⟩

theorem transverse_pencil (d : finrank ℂ D = 2)
    (S : Set (Submodule ℂ V)) (f : S.Finite) (p : ∀ L ∈ S, finrank ℂ L ≤ 1)
    (q : ∀ z : perp r.y, z ≠ 0 → ¬Function.Injective (r.cut z) →
      z.val ∈ D ∨ ∃ L ∈ S, z.val ∈ L)
    (z : perp r.y) (hz : z.val ∈ D) :
    ∃ w : perp r.y, w.val ∉ D ∧ Function.Injective (r.cut w) ∧
      ∀ t : ℂ, t ≠ 0 → Function.Injective (r.cut z - t • r.cut w) := by
  let : Finite ↥S := f
  let H : Option ↥S → Submodule ℂ V
    | none => D
    | some i => i.val ⊔ ray z.val
  have a (i) : finrank ℂ (H i) ≤ 2 := by
    cases i with
    | none => exact d.le
    | some i =>
      exact (i.val.finrank_add_le_finrank_add_finrank (ray z.val)).trans
        (Nat.add_le_add (p _ i.property) (dim_ray _))
  let L (i) := (H i).comap (perp r.y).subtype
  obtain ⟨w,nw,u⟩ := general_vector (show 0 < finrank ℂ (perp r.y) by
    rw [perp_dim r.g.toFrame.right_ne]; decide) L
  have avoid (i) : w.val ∉ H i := by
    intro k
    have m : perp r.y ≤ H i := fun v hv =>
      (show (⟨v,hv⟩ : perp r.y) ∈ L i from (u i k).symm ▸ Submodule.mem_top)
    have b := (Submodule.finrank_mono m).trans (a i)
    rw [perp_dim r.g.toFrame.right_ne] at b
    contradiction
  have nd : w.val ∉ D := avoid none
  refine ⟨w,nd,?_,?_⟩
  · by_contra b
    obtain ⟨J,j,m⟩ := (q _ nw b).resolve_left nd
    exact avoid (some ⟨J,j⟩) (Submodule.mem_sup_left m)
  intro t nt
  by_contra bad
  have l : (z-t • w).val ∉ D := by
    intro e
    have c := D.sub_mem hz (show z.val - t • w.val ∈ D from e)
    rw [sub_sub_cancel] at c
    exact nd ((D.smul_mem_iff nt).mp c)
  have ne : z-t • w ≠ 0 := fun e => l (e.symm ▸ Submodule.zero_mem _)
  have k : r.cut (z-t • w) = r.cut z - t • r.cut w := LinearMap.ext (r.cut_sub w z t)
  obtain ⟨J,j,m⟩ := (q _ ne (by rw [k]; exact bad)).resolve_left l
  apply avoid (some ⟨J,j⟩)
  apply ((J ⊔ ray z.val : Submodule ℂ V).smul_mem_iff nt).mp
  have v := (J ⊔ ray z.val : Submodule ℂ V).sub_mem (Submodule.mem_sup_right (in_ray _))
    (Submodule.mem_sup_left (show z.val - t • w.val ∈ J from m))
  rwa [sub_sub_cancel] at v

end Rank41.Cub

#print axioms Rank41.Cub.Context.one
#print axioms Rank41.Cub.transverse_pencil
