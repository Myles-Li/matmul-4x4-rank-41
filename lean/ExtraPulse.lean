import ExtraPairMotion

/-! # Normalized first variations of the physical rows -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter

open Poles
variable {r : Radial 40} {s : Split r} {b : V} {B : r.pairSpace} {J : Finset (Fin 40)}


open Minor

abbrev horizontal (x : T) : T := (x.1,0,0)

theorem flat_panel (x : T) : r.panel b (horizontal x) = r.surface b x.1 := by
  simp [panel_apply,horizontal]

theorem scaled_shot (g : r.Covered) (x : T) (i : Fin 40) :
    r.shot b B x i = word r B i * sample r b i x := by
  rw [← shot_eq g,Pi.mul_apply,mul_comm]; rfl

theorem Split.pulse (s : Split r) (g : r.Covered) (m : B ∈ r.onPlane b)
    (i : Fin 40) (x : T) : s.seenAt i b B x =
      word r B i * sample r b i (horizontal x) - s.k i * s.coefficient b B (horizontal x) := by
  rw [seen_eq]
  apply eq_sub_iff_add_eq.mpr
  have e := congrFun (s.H_eq g m (horizontal x)) i
  rw [Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_comm _ (s.k i),scaled_shot g] at e
  exact e

theorem Split.pulse_move (s : Split r) (g : r.Covered) {c : V} {C : r.pairSpace}
    (travel : r.slice b C + r.slice c B = 0) (i : Fin 40) (x : T) :
    s.seenAt i b C x + s.seenAt i c B x =
      word r C i * sample r b i (horizontal x) + word r B i * sample r c i (horizontal x) -
        s.k i * s.β (variation r b c B C (horizontal x)) := by
  have v : variation r b c B C (horizontal x) =
      samples r b C x + samples r c B x := by
    change send r.F (r.panel b (horizontal x)) C.val + _ = _
    rw [flat_panel]
    rfl
  have z : samples r b C x + samples r c B x = r.shot b C (horizontal x) + r.shot c B (horizontal x) := by
    rw [shot_apply,shot_apply,flat_panel,flat_panel]
    rfl
  have h := (s.decomp (start_on g travel (horizontal x))).2
  rw [v] at h
  have y := congrFun h i
  rw [Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_comm _ (s.k i)] at y
  rw [eq_sub_iff_add_eq,v]
  change s.reading i (samples r b C x) + s.reading i (samples r c B x) + _ = _
  rw [← map_add]
  apply y.trans
  rw [z,Pi.add_apply,scaled_shot g,scaled_shot g]

end Rank41.Extra

#print axioms Rank41.Extra.Split.pulse_move
