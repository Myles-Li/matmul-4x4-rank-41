import PolesCramer

/-! # Correcting a fixed extra vector by physical rows -/

noncomputable section
namespace Rank41.Poles
open Module Matrix Rank41.Incidence Radial Motion Extn
variable {r : Radial 40}


theorem spare (two : r.I.card = 2) {b : V} {u : r.pairSpace}
    (hi : LinearIndependent ℂ (squares r b)) :
    ∃ x ∈ supportedOff r.I, x ∉ squareSpan r b ∧ syn r u x = 0 := by
  let L := (syn r u).domRestrict (supportedOff r.I)
  have d := dim_off r.I
  rw [two,Fintype.card_fin] at d
  have a := L.finrank_range_add_finrank_ker
  have c := (LinearMap.range L).finrank_le.trans dimM.le
  have j : finrank ℂ (squareSpan r b) = 21 := (finrank_span_eq_card hi).trans pair_card
  have bad : ¬ (LinearMap.ker L).map (supportedOff r.I).subtype ≤ squareSpan r b := by
    intro m
    have e := Submodule.finrank_mono m
    rw [Submodule.finrank_map_subtype_eq] at e
    have bad : 40 ≤ 2 + (16 + 21) :=
      d.symm.le.trans (Nat.add_le_add_left (a.symm.le.trans (Nat.add_le_add c (e.trans j.le))) 2)
    contradiction
  obtain ⟨_,⟨x,m,rfl⟩,z⟩ := SetLike.not_le_iff_exists.mp bad
  exact ⟨_,x.property,z,m⟩

def layout (k : Fin 4 → Fin 6) (η : Fin 4 → V) (H : Fin 6 → Mat4) : Mat4 :=
  Matrix.of fun i j => vecMul (η j) (H (k j)) i

namespace Family
variable (f : Family r) (k : Fin 4 → Fin 6) (η : Fin 4 → V)

theorem layout_runs (i j : Fin 4) :
    Runs (fun t => layout k η (f.response t) i j) (costs f.d k j)
      (layout k η f.limit i j) :=
  ((f.response_runs (k j)).map (atRow (η j))).map (LinearMap.proj i)

def adjustWord (t : ℂ) (j : Fin 4) : V →ₗ[ℂ] Words 40 :=
  (LinearMap.mulLeft ℂ (read r (f.panel t (k j)))).comp ((read r).comp (r.surface (η j)))

theorem syn_adjust (t : ℂ) (j : Fin 4) (z : V) :
    syn r (f.u t) (f.adjustWord k η t j z) =
      vecMulVec z ((layout k η (f.response t)).col j) := by
  rw [syn_eq]
  change out r.F (read r (r.panel (f.a + t • f.b) (slot (k j))) *
    read r (r.surface (η j) z) * word r (f.u t)) = _
  rw [mul_comm (read r _),mul_assoc,(f.finite t).read_shot,read_scale,
    ← (physical_at (f.finite t).physical _).2]
  change r.decode _ _ = _
  rw [r.decode_x _ (r.surface_off f.inf.cov _ _),r.surface_mul _ _ _
    (physical_at (f.finite t).physical _).1]
  rfl

def corrected (x : Words 40) (t : ℂ) :=
  let P := layout k η (f.response t)
  P.det • x - ∑ j, f.adjustWord k η t j (cofactor P (syn r (f.u t) x) j)

theorem corrected_syn (x : Words 40) (t : ℂ) :
    syn r (f.u t) (f.corrected k η x t) = 0 := by
  simp only [corrected,map_sub,map_smul,map_sum,f.syn_adjust,cofactor_total,sub_self]

theorem corrected_at {x : Words 40} {a : ℂ} (h : syn r (f.u a) x = 0) :
    f.corrected k η x a = (layout k η (f.response a)).det • x := by
  simp [corrected,h,cofactor_zero]

theorem corrected_run (x : Words 40) :
    ∃ y, Runs (f.corrected k η x) (∑ i, costs f.d k i) y := by
  let P (t) := layout k η (f.response t)
  let Q := layout k η f.limit
  let V₀ (t) := syn r (f.u t) x
  let w (j : Fin 4) (t : ℂ) := f.adjustWord k η t j (cofactor (P t) (V₀ t) j)
  let v (j : Fin 4) := read r (r.surface (η j) (cofactor Q (syn r f.v x) j)) *
    read r (f.tip (k j))
  have b (j : Fin 4) : Runs (w j) (∑ i, costs f.d k i) (v j) := by
    have a := (cofactor_runs (f.layout_runs k η) (f.syn_runs x) j).map
      ((read r).comp (r.surface (η j)))
    have e := a.bilinear (LinearMap.mul ℂ (Words 40)) ((f.panel_runs (k j)).map (read r))
    rw [change_cost] at e
    have eq : w j = fun t => read r (r.surface (η j) (cofactor (P t) (V₀ t) j)) *
        read r (f.panel t (k j)) := by
      funext t
      exact mul_comm _ _
    rw [eq]
    exact e
  have z := run_sum Finset.univ (fun i _ => b i)
  have a := (run_det (f.layout_runs k η)).map
    ((LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight x)
  exact ⟨_,a.add (z.map (-(LinearMap.id : Words 40 →ₗ[ℂ] Words 40)))⟩

end Family

end Rank41.Poles

#print axioms Rank41.Poles.Family.corrected_syn
#print axioms Rank41.Poles.Family.corrected_run

