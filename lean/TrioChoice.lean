import QuintSpectrum

/-! # The two exceptional groups and the other three tests -/

noncomputable section
namespace Rank41.Radial.Quint
open Module Matrix Rank41.Incidence Restriction Pencil
open CoefficientRankSum RectangularCompletion Twv

variable {r s : Radial 40} {h k : V}


structure Trio (r s : Radial 40) (h k : V) extends Five r s h k where
  L : End ℂ Duo
  action : Acts r h k L
  i₀ : Fin 5
  i₁ : Fin 5
  diff : t i₀ ≠ t i₁
  l₀ : Duo →ₗ[ℂ] ℂ
  l₁ : Duo →ₗ[ℂ] ℂ
  eig₀ : Eigen L l₀ (t i₀)
  eig₁ : Eigen L l₁ (t i₁)
  z : V
  w : V
  nz₀ : u i₀ ⬝ᵥ z ≠ 0
  nz₁ : u i₁ ⬝ᵥ w ≠ 0
  root₀ : (z,t i₀ • z) ∈ center r h k
  root₁ : (w,t i₁ • w) ∈ center r h k

theorem Five.trio (a : Five r s h k) : Nonempty (Trio r s h k) := by
  obtain ⟨L,d⟩ := a.acts
  obtain ⟨t,l,b,q,e,g,v⟩ := a.eigenvalues d
  obtain ⟨_,⟨z,n,m⟩,_⟩ := a.rank_two d e
  obtain ⟨_,⟨w,u,p⟩,_⟩ := a.rank_two d g
  obtain ⟨i,j⟩ := a.active n
  obtain ⟨i',j'⟩ := a.active u
  have y := a.at_index m j
  have x := a.at_index p j'
  subst t b
  exact ⟨⟨a,L,d,i,i',v.symm,l,q,e,g,z,w,j,j',m,p⟩⟩

namespace Trio
variable (a : Trio r s h k)

def rest := (Finset.univ : Finset (Fin 5)) \ {a.i₀,a.i₁}

theorem rest_mem {i} : i ∈ a.rest ↔ i ≠ a.i₀ ∧ i ≠ a.i₁ := by simp [rest]

theorem rest_card : a.rest.card = 3 := by
  have u : a.i₀ ≠ a.i₁ := fun q => a.diff (congrArg a.t q)
  rw [rest,Finset.card_sdiff_of_subset (Finset.subset_univ _)]
  simp [u]

theorem zero₀ {i} (m : i ≠ a.i₀) : a.u i ⬝ᵥ a.z = 0 :=
  by_contra (fun n => m (a.distinct (a.at_index a.root₀ n).symm))

theorem zero₁ {i} (m : i ≠ a.i₁) : a.u i ⬝ᵥ a.w = 0 :=
  by_contra (fun n => m (a.distinct (a.at_index a.root₁ n).symm))

def outerPlane := ray a.z ⊔ ray a.w

theorem outer_dim : finrank ℂ a.outerPlane = 2 := by
  have nz : a.z ≠ 0 := fun e => a.nz₀ (by rw [e,dotProduct_zero])
  have e : a.w ∉ ray a.z := by
    rintro m
    obtain ⟨c,j⟩ := Submodule.mem_span_singleton.mp m
    apply a.nz₁
    rw [← j,dotProduct_smul,a.zero₀ (fun g => a.diff (congrArg a.t g.symm)),smul_zero]
  have j : ray a.z < a.outerPlane := lt_of_le_of_ne le_sup_left
    (fun h => e (h.ge (Submodule.mem_sup_right (in_ray _))))
  have k := Submodule.finrank_lt_finrank_of_lt j
  rw [show finrank ℂ (ray a.z) = 1 from finrank_span_singleton nz] at k
  exact le_antisymm (dim_plane _ _) k

end Trio

end Rank41.Radial.Quint

#print axioms Rank41.Radial.Quint.Five.trio
#print axioms Rank41.Radial.Quint.Trio.rest_card
#print axioms Rank41.Radial.Quint.Trio.outer_dim
