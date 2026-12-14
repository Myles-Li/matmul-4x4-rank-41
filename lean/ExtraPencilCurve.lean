import ExtraExactlyFive

/-! # Extending a general limiting kernel to any affine pencil -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter

open Poles
variable {r : Radial 40} {s : Split r} {b : V} {B : r.pairSpace} {J : Finset (Fin 40)}


theorem pencil_curve (q : Trial r s) (a b : V) :
    ∃ (u : ℂ → r.pairSpace) (d : ℕ) (v : r.pairSpace), Runs u d v ∧ v ≠ 0 ∧
      (∀ t, u t ≠ 0) ∧ v ∈ r.onPlane b ∧ ∀ t : ℂ, u t ∈ r.onPlane (a+t • b) := by
  let _ := Module.addCommMonoidToAddCommGroup ℂ (M := actual r)
  let A := Poles.action r
  have h := (Submodule.finrank_le (actual r)).trans_lt q.more
  obtain ⟨x,nx,kx⟩ := free_polynomial (A a) (A b) h
  obtain ⟨_,e⟩ := x.property
  have nz : x.val ≠ 0 := fun t => nx (Subtype.ext t)
  have on (t : ℂ) : (A a + t • A b) (x.val t) = 0 :=
    congrFun (congrArg Subtype.val kx) t
  obtain ⟨u,d,v,_,p,n,m,ev⟩ := trim (P := fun t u => (A a + t • A b) u = 0) e nz
    (Eventually.of_forall on) (fun _ _ _ ne z => by
      rw [map_smul] at z
      exact (smul_eq_zero.mp z).resolve_left ne)
  have k : Runs (fun t => (A a + t • A b) (u t)) (d+1) (A b v) := by
    have j := ((p.map (A a)).bump).add (Runs.succ 0 (p.map (A b)))
    simpa only [zero_add,LinearMap.add_apply,LinearMap.smul_apply] using j
  refine ⟨u,d,v,p,n,m,?_,fun t => ?_⟩
  · rw [← in_kernel]
    exact k.vanishing ev
  rw [← in_kernel,LinearMap.mem_ker,map_add,map_smul]
  exact k.vanishing_all ev t

theorem simple_kernel (q : Trial r s) (m : finrank ℂ (r.onPlane b) = 1) (a : V) :
    ∀ᶠ t : ℂ in cofinite, finrank ℂ (r.onPlane (a-t • b)) = 1 := by
  let _ := Module.addCommMonoidToAddCommGroup ℂ (M := actual r)
  let A := Poles.action r
  have h := (Submodule.finrank_le (actual r)).trans_lt q.more
  rw [← in_kernel] at m
  filter_upwards [keep_rank (A b) (A a)] with t ht
  rw [← in_kernel,map_sub,map_smul]
  have x := (A b).finrank_range_add_finrank_ker
  have y := (A a - t • A b).finrank_range_add_finrank_ker
  have v := (LinearMap.range (A a - t • A b)).finrank_le
  unfold rk at ht
  unfold A at *
  omega

end Rank41.Extra

#print axioms Rank41.Extra.pencil_curve
#print axioms Rank41.Extra.simple_kernel
