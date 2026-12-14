import PolesLift

/-! # A kernel extension from any four spanning rows -/

noncomputable section
namespace Rank41.Poles
open Module Matrix Rank41.Incidence Radial Motion Extn
variable {r : Radial 40}


def SpansRows (H : Fin 6 → Mat4) :=
  ∀ v : V, (∀ i, H i *ᵥ v = 0) → v = 0

theorem choose_rows {H : Fin 6 → Mat4} (h : SpansRows H) :
    ∃ (k : Fin 4 → Fin 6) (η : Fin 4 → V), (layout k η H).det ≠ 0 := by
  classical
  let R (i : Fin 6 × Fin 4) := (H i.1).row i.2
  have full : Submodule.span ℂ (Set.range R) = ⊤ := by
    by_contra ne
    obtain ⟨x,_,nx⟩ := SetLike.not_le_iff_exists.mp (show ¬ (⊤ : Submodule ℂ V) ≤
      Submodule.span ℂ (Set.range R) from fun e => ne (top_unique e))
    obtain ⟨v,g,e⟩ := separate_vec nx
    apply g
    have z : v = 0 := h v (fun i => by
      funext j
      exact e _ (Submodule.subset_span ⟨(i,j),rfl⟩))
    rw [z,dotProduct_zero]
  obtain ⟨κ,a,ha,hs,hi⟩ := exists_linearIndependent' ℂ R
  let _ := Fintype.ofInjective a ha
  have card : Fintype.card κ = 4 := by
    have k := finrank_span_eq_card hi
    rw [hs,full,finrank_top,dimV] at k
    exact k.symm
  let e := (Fintype.equivFinOfCardEq card).symm
  let k (i) := (a (e i)).1
  let η (i) : V := Pi.single (a (e i)).2 1
  refine ⟨k,η,?_⟩
  have ind := hi.comp e e.injective
  have eq : layout k η H = (Pi.basisFun ℂ (Fin 4)).toMatrix ((R ∘ a) ∘ e) := by
    ext j i
    simp [layout,η,k,R,Basis.toMatrix_apply]
  rw [eq]
  exact volume_ne (Pi.basisFun ℂ (Fin 4)) ind

theorem extra_of_rows (two : r.I.card = 2) (f : Family r) {t : ℂ}
    (h : SpansRows (f.response t)) : Nonempty (Extra f) := by
  obtain ⟨k,η,g⟩ := choose_rows h
  obtain ⟨x,m,n,e⟩ := spare (u := f.u t) two (f.squares t)
  obtain ⟨v,hv⟩ := f.corrected_run k η x
  refine ⟨⟨_,_,_,hv,costs_le _ _,f.corrected_syn k η x,t,?_⟩⟩
  rw [f.corrected_at _ _ e]
  exact ⟨Submodule.smul_mem _ _ m,fun z => n ((Submodule.smul_mem_iff _ g).mp z)⟩

end Rank41.Poles

#print axioms Rank41.Poles.extra_of_rows

