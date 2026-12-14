import ExtraDetect

/-! # A pair of lifts for a repeated restriction of the physical rows -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter

open Poles
variable {r : Radial 40} {s : Split r} {b : V} {B : r.pairSpace} {J : Finset (Fin 40)}


namespace Split
variable (s)

def reading (i : Fin 40) := (LinearMap.proj i).comp ((send r.F r.X).comp s.body)

def seenAt (i : Fin 40) : V →ₗ[ℂ] r.pairSpace →ₗ[ℂ] Extn.Form :=
  (LinearMap.compRight ℂ (LinearMap.compRight (M := T) ℂ (s.reading i))).comp (samples r)

theorem seen_eq (i : Fin 40) (x : T) : s.seenAt i b B x =
    send r.F r.X (s.H b B (x.1,0,0)) i := by
  change s.reading i (send r.F (r.surface b x.1) B.val) =
    s.reading i (send r.F (r.panel b (x.1,0,0)) B.val)
  simp [panel_apply]

abbrev Duo (r : Radial 40) := r.pairSpace × r.pairSpace

def shared (r : Radial 40) (ij : Fin 40 × Fin 40) : Submodule ℂ (Duo r) :=
  LinearMap.ker (((LinearMap.proj ij.1).comp (word r)).coprod
    (-((LinearMap.proj ij.2).comp (word r))))

theorem shared_iff (ij : Fin 40 × Fin 40) (x : Duo r) :
    x ∈ shared r ij ↔ word r x.1 ij.1 = word r x.2 ij.2 := by
  change word r x.1 ij.1 + -word r x.2 ij.2 = 0 ↔ _
  rw [← sub_eq_add_neg,sub_eq_zero]

def tandem (ij : Fin 40 × Fin 40) :
    V →ₗ[ℂ] Duo r →ₗ[ℂ] (r.E × r.E) × Extn.Form where
  toFun c := ((Extn.rows r c).prodMap (Extn.rows r c)).prod
    ((s.seenAt ij.1 c).coprod (-(s.seenAt ij.2 c)))
  map_add' c d := by
    apply LinearMap.ext
    rintro ⟨x,y⟩
    apply Prod.ext
    · rw [map_add]
      rfl
    change s.seenAt ij.1 (c+d) x + -s.seenAt ij.2 (c+d) y =
      (s.seenAt ij.1 c x + -s.seenAt ij.2 c y) + (s.seenAt ij.1 d x + -s.seenAt ij.2 d y)
    simp only [map_add,LinearMap.add_apply]
    abel
  map_smul' t c := by
    apply LinearMap.ext
    rintro ⟨x,y⟩
    apply Prod.ext
    · rw [map_smul]
      rfl
    change s.seenAt ij.1 (t • c) x + -s.seenAt ij.2 (t • c) y = t • (s.seenAt ij.1 c x + -s.seenAt ij.2 c y)
    rw [map_smul,map_smul,LinearMap.smul_apply,LinearMap.smul_apply,smul_add,smul_neg]

end Split

end Rank41.Extra

#print axioms Rank41.Extra.Split.seen_eq
