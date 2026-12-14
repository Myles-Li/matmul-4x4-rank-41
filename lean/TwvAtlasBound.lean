import TwvAtlasRows
import TwvAtlasPlane
import TwvAtlasFaithful

/-! # Counting the lifted four-parameter pencil -/

noncomputable section
namespace Rank41.Twv
open Module Matrix Rank41.Incidence Rank41.Radial
variable {n : ℕ} {r : Radial n}


namespace Atlas
variable (b : Atlas r)

theorem dimW : finrank ℂ b.W ≤ 8 := by
  obtain ⟨u,_,_,_,_,f⟩ := b.faithful_seed
  let v := b.seed u
  let H := ((atCol (b.C *ᵥ v)).prod (atCol (b.D *ᵥ v))).domRestrict b.W
  have i : Function.Injective H := by
    apply (injective_iff_map_eq_zero _).mpr
    intro M h
    exact Subtype.ext (f _ M.property.1
      (b.killed M.property u (congrArg Prod.fst h) (congrArg Prod.snd h)))
  have e := LinearMap.finrank_le_finrank_of_injective i
  rwa [finrank_prod,dimV] at e

theorem faithful_col :
    ∃ a d : ℂ, ∀ M ∈ b.W, M * (a • b.C + d • b.D) = 0 → M = 0 := by
  obtain ⟨u,c,nu,hu,hc,f⟩ := b.faithful_seed
  obtain ⟨a,d,ne,k⟩ := b.killed_func nu hu
  refine ⟨a,d,?_⟩
  intro M h e
  apply f _ h.1
  have kill (v : V) (p : v ∈ perp r.y ⊓ perp c) : M *ᵥ v = 0 := by
    rw [← b.plane_range a d ne hc k] at p
    obtain ⟨x,rfl⟩ := p
    change M *ᵥ b.col a d *ᵥ b.seed x = 0
    rw [mulVec_mulVec,show M * b.col a d = 0 from e,zero_mulVec]
  have z (d : V) (hd : b.toBand.action d u = 0) :
      b.C *ᵥ b.seed u ∈ perp d ∧ b.D *ᵥ b.seed u ∈ perp d := by
    rw [← b.seed_eq,b.coord] at hd
    exact Prod.mk.inj (show _ = ((0,0) : Two) from hd)
  obtain ⟨p,q⟩ := z _ hu
  obtain ⟨s,t⟩ := z _ (b.toBand.action_y _)
  exact b.killed h u (kill _ ⟨s,p⟩) (kill _ ⟨t,q⟩)

include b in
theorem bound (e : Eligible (entries r.A) (entries r.N)) : 40 + r.I.card ≤ n := by
  have ex (v : V) : ∃ w, Carries r.F r.i r.j
      (rowTerm (b.C *ᵥ v) b.s + rowTerm (b.D *ᵥ v) b.t) w := by
    rw [← b.split]
    exact (b.tensor_ok v).2.2
  choose w hw using ex
  refine score (u := w) (ρ := b.rows) (C := b.C) (D := b.D) b.toFrame.cov e ?_ b.high b.sep b.dimW b.faithful_col
  intro M m N l v
  rw [b.rows_eq,b.rows_eq]
  exact pair_square r.correct (hw v) (b.toBand.plain _) (b.toBand.plain _)
    (first_iff.mp m) (first_iff.mp l)

end Atlas

end Rank41.Twv

#print axioms Rank41.Twv.Atlas.dimW
#print axioms Rank41.Twv.Atlas.faithful_col
#print axioms Rank41.Twv.Atlas.bound
