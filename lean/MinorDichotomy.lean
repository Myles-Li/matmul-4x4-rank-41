import MinorWall

/-! # Uniform kernel for a broad two-row system on a general hyperplane -/

noncomputable section
namespace Rank41.Minor
open Module Matrix Rank41.Incidence

open Radial Motion Filter

variable {X Y : Type} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    [AddCommGroup Y] [Module ℂ Y] [FiniteDimensional ℂ Y]
    {A : V →ₗ[ℂ] X →ₗ[ℂ] Y}


open scoped Classical
open Pencil Restriction

def wall (A : V →ₗ[ℂ] X →ₗ[ℂ] Y) : Submodule ℂ V :=
  if p : ∃ C v, Compresses A C v then
    ann (LinearMap.ker (p.choose.mkQ.comp (A.flip p.choose_spec.choose)))
  else ⊤

theorem dichotomy {z : V} (p : ∀ b, rk (A b) ≤ rk (A z))
    (two : rk (A z) = 2) (big : Wide A) :
    (∀ a, LinearMap.ker (A z) ≤ LinearMap.ker (A a)) ∨ ∃ C v, Compresses A C v := by
  let U := LinearMap.range (A z)
  let B := modSpace A U
  by_cases h : ∀ b, rk (B b) ≤ 1
  · have pt : ∃ w v, B w v ≠ 0 := by
      by_contra! no
      have d := big U (by
        rintro b _ ⟨x,rfl⟩
        exact mod_iff.mp (no b x))
      exact (by decide : ¬4 ≤ 2) (d.trans two.le)
    obtain ⟨w,v,nv⟩ := pt
    rcases one_way h nv with keep|all
    · exact (compressed p two rfl h nv keep).imp_right fun ⟨C,hc⟩ => ⟨C,_,hc⟩
    let G := LinearMap.range (A w)
    have d := big (G ⊔ U) (by
      rintro b _ ⟨x,rfl⟩
      obtain ⟨t,k⟩ := all b (show B b x ∈ LinearMap.range (B b) from ⟨x,rfl⟩)
      have m : A b x - A w t ∈ U := by
        apply (Submodule.Quotient.mk_eq_zero _).mp
        change U.mkQ (A b x - A w t) = 0
        rw [map_sub]
        exact sub_eq_zero.mpr k.symm
      exact Submodule.mem_sup.mpr ⟨_,⟨t,rfl⟩,_,m,add_sub_cancel _ _⟩)
    have a := Submodule.finrank_sup_add_finrank_inf_eq G U
    have b := Twv.balance G U.mkQ
    rw [Submodule.ker_mkQ] at b
    have j : finrank ℂ (G.map U.mkQ) ≤ 1 := by
      rw [← LinearMap.range_comp]
      exact h w
    change finrank ℂ U = 2 at two
    omega
  push Not at h
  obtain ⟨w,g⟩ := h
  exact Or.inl (uniform p (w := w) (two.le.trans g))

theorem broad {z y : V} (p : ∀ b, rk (A b) ≤ rk (A z))
    (two : rk (A z) = 2) (big : Wide A) (o : y ∈ wall A → wall A = ⊤)
    {D : Submodule ℂ V} (dc : finrank ℂ D = 2) (sub : D ≤ perp y)
    (e : ∀ b ∈ D, LinearMap.range (A b) ≤ LinearMap.range (A z)) :
    ∀ a, LinearMap.ker (A z) ≤ LinearMap.ker (A a) := by
  rcases dichotomy p two big with h|h
  · exact h
  rw [wall,dif_pos h] at o
  have x := on_wall h.choose_spec.choose_spec big two dc sub e
  exact (x.2 (o x.1)).elim

end Rank41.Minor

#print axioms Rank41.Minor.broad
