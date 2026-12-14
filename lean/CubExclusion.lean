import CubTransverse
import CubUnique
import PencilChain

/-! # Exclusion of the ternary pencil with six paired inputs -/

noncomputable section
namespace Rank41.Cub
open Module Matrix Rank41.Incidence
open CoefficientRankSum RectangularCompletion Restriction Pencil
open scoped Classical

variable {r : Radial 40}

theorem Context.impossible (h : Context r) : False := by
  obtain ⟨P⟩ := r.projection_exists h.dim
  obtain ⟨D,d,l,S,f,p,q⟩ := h.one
  obtain ⟨u,hu,nu⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show D ≠ ⊥ from fun e => by rw [e,finrank_bot] at d; contradiction)
  obtain ⟨w,b⟩ := basis_of (r := r) (z := ⟨u,l hu⟩) d l hu
    (fun e => nu (congrArg Subtype.val e))
  obtain ⟨t,o⟩ := (b.regular h P).exists
  let z := (⟨u,l hu⟩ : perp r.y) + t • w
  have a : Along (r := r) D z w := b.points t
  obtain ⟨v,nv,j,k⟩ := transverse_pencil d S f p q z a.ends.1
  have dim : finrank ℂ r.E = finrank ℂ r.cokernel := by
    have c := r.dim_cokernel
    rw [h.entries,h.count] at c
    rw [h.entries]
    omega
  have bij := And.intro j ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp j)
  obtain ⟨x,y,nx,c,m⟩ := pencil_chain (r.cut v) (r.cut z) bij (a.cut_ne h o) k
  exact nv ((At.make a h o nx c).chain_mem m)

theorem exclude (r : Radial 40) (g : r.Rich) (o : Generic r.F r.y)
    (d : finrank ℂ r.simult = 16) (e : finrank ℂ r.E = 3)
    (f : finrank ℂ r.pairSpace = 6) : False :=
  (show Context r from ⟨g,o,d,e,f⟩).impossible

end Rank41.Cub

#print axioms Rank41.Cub.Context.impossible
#print axioms Rank41.Cub.exclude
