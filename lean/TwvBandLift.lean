import TwvBand

/-! # Injective coefficient lifting along the second direction -/

noncomputable section
namespace Rank41.Twv
open Module Matrix Rank41.Incidence Rank41.Radial
variable {n : ℕ} {r : Radial n}


namespace Band
variable (b : Band r)

theorem lift_row (x : Two) :
    ∃ S : V →ₗ[ℂ] Two, S r.y = x ∧ S b.b = 0 ∧
      Compatible r.F r.i r.j (b.row.comp S) := by
  obtain ⟨T,hT,ty,tb,h⟩ := b.toFrame.normal_lift b.two b.wide
    (b.stable _ (b.flat x))
  have d (c : V) : ∃ z, b.row z = T c := by
    obtain ⟨v,hv,e⟩ := h c
    have u : v ∈ LinearMap.range b.J := by rwa [b.eq,LinearMap.mem_ker]
    obtain ⟨z,rfl⟩ := u
    exact ⟨z,e⟩
  choose f hf using d
  let S : V →ₗ[ℂ] Two :=
    { toFun := f
      map_add' := fun c d => b.row_inj (by rw [hf,map_add,map_add,hf,hf])
      map_smul' := fun l c => b.row_inj (by rw [hf,map_smul,map_smul,hf]; rfl) }
  have e : b.row.comp S = T := LinearMap.ext hf
  refine ⟨S,b.row_inj ((hf _).trans ty),b.row_inj ((hf _).trans
    (tb.trans (map_zero _).symm)),?_⟩
  rwa [e]

theorem lift_all :
    ∃ S : Two →ₗ[ℂ] V →ₗ[ℂ] Two, ∀ x, S x r.y = x ∧ S x b.b = 0 ∧
      Compatible r.F r.i r.j (b.row.comp (S x)) := by
  obtain ⟨U,yU,bU,hU⟩ := b.lift_row (1,0)
  obtain ⟨W,yW,bW,hW⟩ := b.lift_row (0,1)
  let S := (LinearMap.fst ℂ ℂ ℂ).smulRight U + (LinearMap.snd ℂ ℂ ℂ).smulRight W
  refine ⟨S,?_⟩
  intro x
  change (x.1 • U + x.2 • W) r.y = x ∧ (x.1 • U + x.2 • W) b.b = 0 ∧
    Compatible _ _ _ (b.row.comp (x.1 • U + x.2 • W))
  refine ⟨by simp [yU,yW],by simp [bU,bW],?_⟩
  have e : b.row.comp (x.1 • U + x.2 • W) = x.1 • b.row.comp U + x.2 • b.row.comp W := by
    apply LinearMap.ext
    intro c
    simp only [LinearMap.comp_apply,LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul]
  rw [e]
  let L := system r.F r.i r.j
  exact L.add_mem (L.smul_mem _ hU) (L.smul_mem _ hW)

end Band

end Rank41.Twv

#print axioms Rank41.Twv.Band.lift_all
