import ExtraParallel

/-! # A single slice detects every symmetric relation -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter

open Poles
variable {r : Radial 40} {s : Split r} {b : V} {B : r.pairSpace} {J : Finset (Fin 40)}


variable {H : T →ₗ[ℂ] Mat4} {Q W : Extn.Quad} {i j : Fin 4}

theorem detect_row (inj : Function.Injective H) {x : T} (h : x ≠ 0) :
    ∃ k l : Fin 4, rowSlice H k l x ≠ 0 := by
  by_contra! n
  apply h
  apply inj
  rw [map_zero]
  exact Matrix.ext n

theorem pick_stripe (inj : Function.Injective H) (q : Extn.Sym Q) (h : Q ≠ 0) :
    ∃ i j : Fin 4, stripe H Q i j ≠ 0 := by
  by_contra! n
  apply h
  apply LinearMap.ext
  intro l
  change Q l = 0
  by_contra z
  obtain ⟨i,j,k⟩ := detect_row inj z
  exact k ((q _ _).trans (by rw [show Q (rowSlice H i j) = 0 from n i j,map_zero]))

theorem stripe_witness (inj : Function.Injective H) (q : Extn.Sym Q)
    (h : stripe H Q i j ≠ 0) (all : ∀ k, ∃ c : ℂ, stripe H Q k = c • stripe H Q i) :
    ∃ l, rowSlice H i l (stripe H Q i j) ≠ 0 := by
  obtain ⟨k,l,n⟩ := detect_row inj h
  obtain ⟨c,e⟩ := all k
  refine ⟨l,fun z => n ?_⟩
  change rowSlice H k l (Q (rowSlice H i j)) = 0
  rw [q,show Q (rowSlice H k l) = _ from congrFun e l,Pi.smul_apply,map_smul]
  change c • rowSlice H i j (Q (rowSlice H i l)) = 0
  rw [q,show rowSlice H i l (Q (rowSlice H i j)) = 0 from z,smul_zero]

theorem vanish_stripe (inj : Function.Injective H) (w : Extn.Sym W)
    {l} (h : rowSlice H i l (stripe H Q i j) ≠ 0)
    (all : ∀ k, ∃ c : ℂ, stripe H W k = c • stripe H Q i)
    (m : stripe H W i = 0) : W = 0 := by
  by_contra z
  obtain ⟨k,o,n⟩ := pick_stripe inj w z
  obtain ⟨c,e⟩ := all k
  have cn : c ≠ 0 := by
    intro hz
    exact n (by rw [e,hz,zero_smul,Pi.zero_apply])
  apply (smul_ne_zero cn h)
  rw [← map_smul,← Pi.smul_apply,← e]
  change rowSlice H i l (W (rowSlice H k j)) = 0
  rw [w,show W (rowSlice H i l) = 0 from congrFun m l,map_zero]

end Rank41.Extra

#print axioms Rank41.Extra.vanish_stripe
#print axioms Rank41.Extra.stripe_witness
