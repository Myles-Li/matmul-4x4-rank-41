import ExtraPencilCurve

/-! # Polynomial row tests along arbitrary pencils -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter

open Poles
variable {r : Radial 40} {s : Split r} {b : V} {B : r.pairSpace} {J : Finset (Fin 40)}


variable {a : V} {u : ℂ → r.pairSpace} {d : ℕ}

theorem line_slot (r : Radial 40) (a b : V) (i : Fin 6) :
    Runs (fun t : ℂ => r.panel (a + t • b) (slot i)) (wt i) (r.panel b (slot i)) := by
  by_cases e : i.val < 4
  · have l : (slot i).2.1 = 0 := if_neg (by omega)
    have k : (slot i).2.2 = 0 := if_neg (by omega)
    simp only [wt,e,if_true,panel_apply,l,k,zero_smul,add_zero,
      surface_apply,vecMulVec_add,vecMulVec_smul,map_add,map_smul]
    exact Runs.succ _ (.const _)
  have h : i = 4 ∨ i = 5 := by omega
  rcases h with rfl|rfl
  · simp only [panel_four]; exact .const _
  · simp only [panel_five]; exact .const _


theorem body_runs (s : Split r) (g : r.Covered) (a b : V) (p : Runs u d B) (i : Fin 6) :
    Runs (fun t : ℂ => s.H (a + t • b) (u t) (slot i)) (d + wt i) (s.H b B (slot i)) := by
  have h := p.map (word r)
  have l := (line_slot r a b i).map (read r)
  have c := (l.bilinear (LinearMap.mul ℂ (Words 40)) h).map s.body
  rw [Nat.add_comm] at c
  change Runs (fun t => s.body (read r (r.panel (a+t • b) (slot i)) * word r (u t))) _
    (s.body (read r (r.panel b (slot i)) * word r B)) at c
  simp only [shot_eq g] at c
  exact c

variable {ι : Type} {k : ι → Fin 6} {η : ι → V}

def SelectedRows (s : Split r) (b : V) (B : r.pairSpace) (k : ι → Fin 6) (η : ι → V) :=
  LinearIndependent ℂ (fun i => vecMul (η i) (s.H b B (slot (k i))))

theorem SelectedRows.same (h : SelectedRows s b B k η)
    (m : B ∈ r.onPlane b) (n : B ≠ 0) (e : finrank ℂ (r.onPlane b) = 1)
    {C : r.pairSpace} (v : C ∈ r.onPlane b) (z : C ≠ 0) : SelectedRows s b C k η := by
  have p : Extn.line B = r.onPlane b :=
    Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr m)
      (e.le.trans (finrank_span_singleton n).ge)
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp (p.ge v)
  have nc : c ≠ 0 := fun j => z (by rw [j,zero_smul])
  unfold SelectedRows
  apply LinearIndependent.of_comp (c⁻¹ • (LinearMap.id : V →ₗ[ℂ] V))
  have t : (c⁻¹ • (LinearMap.id : V →ₗ[ℂ] V)) ∘
      (fun i => vecMul (η i) (s.H b (c • B) (slot (k i)))) =
      (fun i => vecMul (η i) (s.H b B (slot (k i)))) := by
    funext i
    change c⁻¹ • vecMul (η i) (s.body (send r.F (r.panel b (slot (k i))) (c • B.val))) = _
    rw [map_smul,map_smul,vecMul_smul,inv_smul_smul₀ nc]
    rfl
  rw [t]
  exact h

end Rank41.Extra

#print axioms Rank41.Extra.SelectedRows.same
#print axioms Rank41.Extra.body_runs
