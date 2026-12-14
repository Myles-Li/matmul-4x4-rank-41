import QuintSpread

/-! # Each scalar component has rank at most two when the image plane moves -/

noncomputable section
namespace Rank41.Radial.Quint
open Module Matrix Rank41.Incidence Restriction Pencil
open CoefficientRankSum RectangularCompletion

variable {r s : Radial 40}

namespace Pivot
variable {X Y : Type} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    [AddCommGroup Y] [Module ℂ Y] [FiniteDimensional ℂ Y]
    {A : V →ₗ[ℂ] X →ₗ[ℂ] Y} {y : V} {u : X} {q : Y →ₗ[ℂ] ℂ}


omit [FiniteDimensional ℂ X] in
theorem proportional {l m : X →ₗ[ℂ] ℂ} (p : ∀ x, l x = 0 → m x = 0) :
    ∃ c : ℂ, ∀ x, m x = c * l x := by
  obtain ⟨g,e⟩ := Extn.factor_ker l m p
  exact ⟨g 1,fun x => by
    rw [e,mul_comm,← smul_eq_mul,← map_smul,smul_eq_mul,mul_one]⟩

variable (h : Data A y u q)
include h

theorem cuts (l : Y →ₗ[ℂ] ℂ) (p : l.comp (A y) ≠ 0)
    {w : V} (e : l (A w u) = 0) {x : X} (m : l (A y x) = 0) : l (A w x) = 0 := by
  have aux (z : V) (b : l (A z u) = 0) (nz : A z u ≠ 0) : l (A z x) = 0 := by
    have d := detect h nz
    have g {a : Y} (j : a ∈ line (A z u)) : l a = 0 := by
      obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp j
      rw [map_smul,b,smul_zero]
    obtain ⟨c,k⟩ := proportional (l := q.comp (A z)) (m := l.comp (A y))
      (fun _ t => g (alignment h d nz t))
    have nc : c ≠ 0 := fun v => p (LinearMap.ext fun a => (k a).trans (by rw [v,zero_mul];rfl))
    exact g (slice (h.bound z) d (h.seen z) nz
      ((mul_eq_zero.mp ((k x).symm.trans m)).resolve_left nc))
  by_cases n : A w u = 0
  · obtain ⟨v,b,d⟩ := outside_kernel (A.flip u) (by rw [rk,h.hit];exact h.two.ge)
      (l.comp (A.flip u))
    change l (A v u) = 0 at b
    have t := aux (v+w) (by rw [map_add,LinearMap.add_apply,n,add_zero,b])
      (by rw [map_add,LinearMap.add_apply,n,add_zero];exact d)
    rwa [map_add,LinearMap.add_apply,map_add,aux v b d,zero_add] at t
  exact aux w e n

theorem scalar_rank (l : Y →ₗ[ℂ] ℂ) (G : X →ₗ[ℂ] V)
    (small : finrank ℂ X ≤ 3) (e : ∀ x w, G x ⬝ᵥ w = l (A w x)) : rk G ≤ 2 := by
  by_cases n : l.comp (A y) = 0
  · have z : G u = 0 := by
      apply dot_tests
      intro w
      have m : A w u ∈ LinearMap.range (A y) := h.hit.le ⟨w,rfl⟩
      obtain ⟨x,p⟩ := m
      rw [dotProduct_comm,e,← p]
      exact LinearMap.congr_fun n x
    have d := G.finrank_range_add_finrank_ker
    have m : LinearMap.ker G ≠ ⊥ := fun v => by
      have a : u = 0 := v.le (LinearMap.mem_ker.mpr z)
      have b : rk (A.flip u) = 2 := by rw [rk,h.hit];exact h.two
      rw [a,map_zero,rk,LinearMap.range_zero,finrank_bot] at b
      contradiction
    have p := Nat.pos_of_ne_zero (fun g => m (Submodule.finrank_eq_zero.mp g))
    unfold rk
    omega
  let f := l.comp (A y)
  have sub : LinearMap.range (G.domRestrict (LinearMap.ker f)) ≤ ray (G u) := by
    rintro _ ⟨x,rfl⟩
    obtain ⟨c,t⟩ := proportional (l := dotLeft (G u)) (m := dotLeft (G x.val)) (by
      intro w j
      change G x.val ⬝ᵥ w = 0
      rw [e]
      exact cuts h l n ((e u w).symm.trans j) x.property)
    refine Submodule.mem_span_singleton.mpr ⟨c,?_⟩
    apply sub_eq_zero.mp
    apply dot_tests
    intro w
    rw [dotProduct_comm,sub_dotProduct,smul_dotProduct,sub_eq_zero]
    exact (t w).symm
  exact (rk_restrict f G).trans (Nat.add_le_add
    ((LinearMap.range f).finrank_le.trans (finrank_self ℂ).le)
    ((Submodule.finrank_mono sub).trans (dim_ray _)))

end Pivot

end Rank41.Radial.Quint

#print axioms Rank41.Radial.Quint.Pivot.cuts
#print axioms Rank41.Radial.Quint.Pivot.scalar_rank
