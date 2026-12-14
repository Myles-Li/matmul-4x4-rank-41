import ExtnKrylov
import ExtnProduct

/-! # Cauchy bounds exclude infinitely many square roots on a fixed panel -/

noncomputable section
namespace Rank41.Extn
open Module Matrix Rank41.Incidence Radial Motion Pencil Filter
variable {n : ℕ} (r : Radial n)

variable {r} {b : V}

namespace Track
variable (k : Track r b)

theorem mixed : finrank ℂ (blends k.S) ≤ finrank ℂ ↥(k.S.map k.code * k.U) + 1 :=
  k.product_lower _ (fun _ h j _ m => k.no_read h j m)

theorem eight : finrank ℂ ((r.thin b).map k.scaled) ≤ 8 :=
  (Submodule.finrank_map_le _ _).trans (r.dim_thin k.good.normal.1).le

theorem four : finrank ℂ k.S = 4 := by
  obtain ⟨lo,hi⟩ := k.sizeS
  by_contra n
  have d : finrank ℂ k.S = 3 := by omega
  have e : k.S.map k.code = LinearMap.range (k.code.comp k.m.P) ⊔
      LinearMap.range (k.code.comp k.m.L) := by
    rw [S,Submodule.map_sup,← LinearMap.range_comp,← LinearMap.range_comp]
  have t := Submodule.finrank_map_le k.code k.S
  rw [e,d] at t
  have p := k.projected_free
  have h := Cauchy.conic (t := k.t) (U := k.U) k.no_group k.whole_input k.eight p.left
    (g := k.code.comp k.m.L) k.code_L p.apart dim_two t e.le
  have m := k.mixed
  have s := blends_size k.S
  rw [d] at s
  omega

theorem covers : r.thin b ≤ k.W₀ := by
  have sub : k.W₀ ≤ r.thin b := inf_le_left
  have le : k.W₀.map k.scaled ≤ (r.thin b).map k.scaled := Submodule.map_mono sub
  obtain ⟨x,hx⟩ := Cauchy.cover_all (t := k.t) (U := k.U) k.no_group k.whole_input
  obtain ⟨y,hy⟩ := Cauchy.cover_all (t := k.t) (U := k.S.map k.code) (k.no_group.mono le)
    k.partial_input
  have p := Cauchy.product_size hy hx
  have m := k.mixed
  have s := blends_size k.S
  rw [k.four] at s
  have t := k.eight
  have w := Submodule.finrank_map_le k.scaled k.W₀
  apply (Submodule.eq_of_le_of_finrank_le sub ?_).ge
  rw [r.dim_thin k.good.normal.1]
  omega

include k in
theorem impossible : False := by
  have h := Cauchy.square (t := k.t) (U := k.U) k.no_group k.whole_input
  have c : ∀ i ∈ visible (r.thin b), i ∈ k.J := by
    rintro i ⟨w,hw,nw⟩
    exact Classical.byContradiction fun n => nw ((k.covers hw).2 i n)
  have m : finrank ℂ (blends ⊤) ≤ finrank ℂ ↥(k.U * k.U) + 1 :=
    k.product_lower ⊤ (fun i hi n => (n (c i hi)).elim)
  have s := blends_size ⊤
  rw [finrank_top,dimT] at s
  have e := k.eight
  omega

end Track

theorem no_many (a : Good r b) (t : Flexible r b) (h : Many r b) : False := by
  obtain ⟨k⟩ := Track.choose a t h
  exact k.impossible

end Rank41.Extn

#print axioms Rank41.Extn.no_many
