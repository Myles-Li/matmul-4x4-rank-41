import ExtraFourth

/-! # Maximizing the rank of a row projection on the limiting panel -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter

open Poles
variable {r : Radial 40} {s : Split r} {b : V} {B : r.pairSpace} {J : Finset (Fin 40)}


def projectRow (H : T →ₗ[ℂ] Mat4) : V →ₗ[ℂ] T →ₗ[ℂ] V where
  toFun c := (atRow c).comp H
  map_add' c d := LinearMap.ext fun x => add_vecMul (H x) c d
  map_smul' t c := LinearMap.ext fun x => smul_vecMul t c (H x)

def Highest (H : T →ₗ[ℂ] Mat4) (a : V) := ∀ c, rk (projectRow H c) ≤ rk (projectRow H a)

theorem high_general (H : T →ₗ[ℂ] Mat4) : General (Highest H) := by
  obtain ⟨⟨x,h⟩,p⟩ := rank_general (fun _ : Unit => projectRow H)
  exact ⟨⟨x,h ()⟩,fun y q v => (p _ (fun _ => q) v).mono fun _ k => k ()⟩

theorem high_scale {a : V} (h : Highest (s.H b B) a) (t : ℂ) (nt : t ≠ 0) :
    Highest (s.H b (t • B)) a := by
  have e (c : V) (x : T) :
      projectRow (s.H b (t • B)) c x = t • projectRow (s.H b B) c x := by
    change vecMul c (s.body (send r.F (r.panel b x) (t • B.val))) =
      t • vecMul c (s.body (send r.F (r.panel b x) B.val))
    rw [map_smul,map_smul,vecMul_smul]
  intro c
  apply le_trans _ (le_trans (h c) _)
  · exact rk_mono (fun x z => (e c x).trans (by rw [z,smul_zero]))
  apply rk_mono
  intro x z
  rw [e] at z
  exact (smul_eq_zero.mp z).resolve_left nt

theorem high_at (p : Point r s b) :
    ∃ W, General W ∧ ∀ a, W a → ∀ C ∈ r.onPlane b, C ≠ 0 → Highest (s.H b C) a := by
  obtain ⟨u,m,n⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (show r.onPlane b ≠ ⊥ by
    intro e; have v := p.dim; rw [e,finrank_bot] at v; contradiction)
  refine ⟨_,high_general (s.H b u),?_⟩
  intro a h C v z
  have e : Extn.line u = r.onPlane b :=
    Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr m)
      (p.dim.le.trans (finrank_span_singleton n).ge)
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp (e.ge v)
  exact high_scale h c (fun y => z (by rw [y,zero_smul]))

end Rank41.Extra

#print axioms Rank41.Extra.high_at
