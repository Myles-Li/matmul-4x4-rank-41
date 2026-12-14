import PlainBasis

/-! # A nonzero simple tensor in a binary space of two by two maps -/

noncomputable section
namespace Rank41.Twv
open Module Matrix Rank41.Incidence Rank41.Radial
open Pencil Restriction CoefficientRankSum RectangularCompletion

namespace Pencil2
variable {X E Z D : Type}
    [AddCommGroup X] [Module ℂ X]
    [AddCommGroup E] [Module ℂ E]
    [AddCommGroup Z] [Module ℂ Z]
    [AddCommGroup D] [Module ℂ D]

theorem another [FiniteDimensional ℂ X] (d : finrank ℂ X = 2) (x : X) (n : x ≠ 0) :
    ∃ y : X, ∀ c : ℂ, y ≠ c • x := by
  by_contra! k
  have h : Submodule.span ℂ {x} = ⊤ := by
    apply top_unique
    intro y _
    obtain ⟨c,e⟩ := k y
    exact Submodule.mem_span_singleton.mpr ⟨c,e.symm⟩
  have g := finrank_span_singleton (K := ℂ) n
  rw [h,finrank_top,d] at g
  contradiction

theorem binary [FiniteDimensional ℂ D] [FiniteDimensional ℂ E]
    {H : Submodule ℂ (D →ₗ[ℂ] E)} (d : finrank ℂ D = 2)
    (t : finrank ℂ E = 2) (h : finrank ℂ H = 2) :
    ∃ b : D →ₗ[ℂ] ℂ, b ≠ 0 ∧ ∃ e : E, e ≠ 0 ∧ strip b e ∈ H := by
  let : Nontrivial H := finrank_pos_iff.mp (show 0 < finrank ℂ H by omega)
  obtain ⟨f,n⟩ := exists_ne (0 : H)
  obtain ⟨g,p⟩ := another h f n
  obtain ⟨u,nu,v,nv,k⟩ : ∃ u : H, u ≠ 0 ∧ ∃ v : D, v ≠ 0 ∧ u.val v = 0 := by
    rcases singular_member f.val g.val (by omega) (by omega) with
      ⟨v,l,m⟩ | ⟨c,v,l,m⟩
    · exact ⟨f,n,v,l,m⟩
    exact ⟨g - c • f,sub_ne_zero.mpr (p c),v,l,sub_eq_zero.mpr m⟩
  obtain ⟨w,l⟩ := another d v nv
  obtain ⟨b,a,m⟩ := Submodule.exists_le_ker_of_notMem
    (show w ∉ Submodule.span ℂ {v} by
      intro y
      obtain ⟨c,r⟩ := Submodule.mem_span_singleton.mp y
      exact l c r.symm)
  have nb : b ≠ 0 := by intro y;exact a (by rw [y];rfl)
  have eq : Submodule.span ℂ {v} = LinearMap.ker b := by
    apply Submodule.eq_of_le_of_finrank_le m
    rw [finrank_span_singleton nv]
    have j := hyperplane nb
    omega
  obtain ⟨x,r⟩ := unit_at nb
  have j : strip b (u.val x) = u.val := by
    apply supported_strip r
    have c : LinearMap.ker b ≤ LinearMap.ker u.val :=
      eq ▸ Submodule.span_le.mpr (Set.singleton_subset_iff.mpr k)
    exact fun _ y => c y
  refine ⟨b,nb,u.val x,?_,by rw [j];exact u.property⟩
  intro z
  rw [z,map_zero] at j
  exact nu (Subtype.ext j.symm)

end Pencil2

end Rank41.Twv

#print axioms Rank41.Twv.Pencil2.binary
