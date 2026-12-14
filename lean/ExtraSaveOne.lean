import ExtraLocalDifference

/-! # Saving one degree from two nonproportional components -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter

open Poles
variable {r : Radial 40} {s : Split r} {b : V} {B : r.pairSpace} {J : Finset (Fin 40)}


theorem fill_degree {d : ℕ} {v : ℂ} {u : ℂ → ℂ} (p : Runs u d v) (n : u ≠ 0) :
    ∃ (h : ℂ → ℂ) (a : ℂ), Curve h ∧ Runs (fun t => u t * h t) d a ∧ a ≠ 0 := by
  induction d generalizing v with
  | zero =>
    have m : v ≠ 0 := fun e => n (funext fun t => (p.at_zero t).trans e)
    exact ⟨_,v,Curve.const 1,by simpa using p,m⟩
  | succ d ih =>
    by_cases e : v = 0
    · subst v
      obtain ⟨w,k⟩ := p.lower
      obtain ⟨h,a,b,g,j⟩ := ih k
      refine ⟨fun t => t * h t,a,Curve.id.smul b,?_,j⟩
      have t := Runs.succ 0 g
      simpa only [zero_add,smul_eq_mul,mul_left_comm _ (u _)] using t
    exact ⟨_,v,Curve.const 1,by simpa using p,e⟩

theorem save_one {d : ℕ} {x y : ℂ} {u v : ℂ → ℂ} (p : Runs u (d+1) x) (q : Runs v (d+1) y)
    (ny : y ≠ 0) (n : ∀ c : ℂ, (fun t => u t - c * v t) ≠ 0) :
    ∃ (g : ℂ → ℂ) (a : ℂ), Runs g d a ∧ a ≠ 0 ∧ ∀ b, DivAt g u b ∨ DivAt g v b := by
  let c := x/y
  have z := p.add (q.map ((-c) • (LinearMap.id : ℂ →ₗ[ℂ] ℂ)))
  simp only [LinearMap.smul_apply,LinearMap.id_apply,smul_eq_mul,neg_mul,← sub_eq_add_neg,
    show c*y = x from div_mul_cancel₀ _ ny,sub_self] at z
  obtain ⟨w,k⟩ := z.lower
  obtain ⟨h,a,b,g,j⟩ := fill_degree k (n c)
  refine ⟨_,_,g,j,fun t => ?_⟩
  exact (local_difference p q t c).imp (fun m => m.multiply b) (fun m => m.multiply b)

end Rank41.Extra

#print axioms Rank41.Extra.save_one
