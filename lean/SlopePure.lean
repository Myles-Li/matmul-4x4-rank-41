import SlopeClear

/-! # A rank-one section gives a normalized pure tensor -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r} (d : Chart t)


namespace Chart
variable {d}

theorem Thin.pure (q : d.Thin) :
    ∃ z : V, r.y ⬝ᵥ z = 1 ∧ ∃ u ∈ muted t d.j, signal 40 d.f u = z ∧ rowTerm z u ∈ t.pool := by
  obtain ⟨Z,k,n,h⟩ := q
  have a : Joint t d.j d.f := fun w p v u => d.joint w p u v
  let B := shape 40 d.f Z
  have nb : B ≠ 0 := fun v => n (d.cut_faith a k v)
  have l : B r.y ≠ 0 := fun v => (by decide : ¬2 ≤ 1) ((d.cut_rank a k nb v).trans h)
  have s (v) : ∃ c : ℂ, c • B r.y = B v :=
    Submodule.mem_span_singleton.mp (Seven.line_comparison h
      (show B r.y ∈ LinearMap.range B from ⟨_,rfl⟩) l
      (Submodule.mem_span_singleton_self _) ⟨_,rfl⟩)
  have b : Sym B := symmetric _ ((t.pool_iff _).mp k.1).1
  have m : r.y ⬝ᵥ B r.y ≠ 0 := by
    intro e
    apply l
    apply dot_tests
    intro v
    obtain ⟨c,z⟩ := s v
    rw [b,← z,dotProduct_smul,e,smul_zero]
  let u := (r.y ⬝ᵥ B r.y)⁻¹
  let z := u • B r.y
  have j : r.y ⬝ᵥ z = 1 := by
    rw [show z = u • B r.y from rfl,dotProduct_smul,smul_eq_mul]
    exact inv_mul_cancel₀ m
  refine ⟨z,j,u • Z r.y,(muted t d.j).smul_mem _ (cut_at k _),by rw [map_smul];rfl,?_⟩
  have v : rowTerm z (Z r.y) = Z := by
    apply LinearMap.ext
    intro x
    obtain ⟨c,t'⟩ := s x
    have e : x ⬝ᵥ z = c := by
      rw [show z = u • B r.y from rfl,dotProduct_smul,b,← t',dotProduct_smul,
        smul_comm u c,show u • (r.y ⬝ᵥ B r.y) = 1 from inv_mul_cancel₀ m,smul_eq_mul,mul_one]
    rw [rowTerm_eq,e]
    have w := (muted t d.j).smul_mem c (cut_at k r.y)
    have p := (muted t d.j).add_mem w ((muted t d.j).smul_mem (-1 : ℂ) (cut_at k x))
    have e' := d.joint_faith d.joint p.1
      (by rw [map_add,map_smul,map_smul,neg_one_smul,← sub_eq_add_neg,sub_eq_zero];exact t') p.2
    rw [← datum_sub] at e'
    exact sub_eq_zero.mp e'
  have f : rowTerm z (u • Z r.y) = u • rowTerm z (Z r.y) := by
    apply LinearMap.ext
    intro x
    rw [LinearMap.smul_apply,rowTerm_eq,rowTerm_eq,smul_comm]
  rw [f,v]
  exact t.pool.smul_mem _ k.1

end Chart

end Rank41.Ten

#print axioms Rank41.Ten.Chart.Thin.pure
