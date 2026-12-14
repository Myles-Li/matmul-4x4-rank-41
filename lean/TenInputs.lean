import FullCorners
import FibreDirections

/-! # Ten independent inputs on three inner coordinates -/

noncomputable section
namespace Rank41.Restriction
open Module Matrix Rank41.Incidence

open CoefficientRankSum RectangularCompletion


variable {ι : Type} [Fintype ι] {G : Square ℂ ι} {D : Submodule ℂ V}
    {T : Submodule ℂ Mat4} {x y : V}

theorem ten_cost (c : CorrectOn G T) (d : finrank ℂ D = 3) (col : T ≤ columnsIn D)
    (t : 10 ≤ finrank ℂ T) : 28 ≤ Fintype.card ι := by
  classical
  by_contra! small
  have n := block_bound D _ T col (pool_contains G T c)
  rw [d] at n
  have high := (pool G).finrank_le.trans dimV.le
  have h : finrank ℂ (pool G) = 4 := by omega
  have low := output_floor G
  rw [h] at low
  have : Nontrivial D := Module.finrank_pos_iff.mp (by rw [d]; decide)
  obtain ⟨u,nu⟩ := exists_ne (0 : D)
  obtain ⟨a,na,k⟩ := ordinary (mask G D T) u nu
  let x := a.val
  have nx : x ≠ 0 := fun e => na (Subtype.ext e)
  have f := fiber_bound G D T c col a.property nx
  rw [d,h] at f
  let H := fiber T x
  have dim : 2 ≤ finrank ℂ H :=
    (show ∀ m r : ℕ, 10 ≤ m → m+4 ≤ 4*3+r → 2 ≤ r by intros; omega) _ _ t f
  apply Nat.not_le.mpr small
  apply corner_cost c d col t dim
  intro v hv z hz
  let R (i : ι) := LinearMap.ker (((G.right i).comp (rowOuter x)).domRestrict H)
  let Q := (fiber T z).comap H.subtype
  obtain ⟨w,nw,o⟩ := general_vector ((show 0 < 2 by decide).trans_le dim)
    (Sum.elim R (fun _ : Unit => Q))
  have p : Point G D T x w.val := by
    refine ⟨a.property,nx,w.property,fun e => nw (Subtype.ext e),?_,?_⟩
    · intro q hq i hi
      have j : R i = ⊤ := o (.inl i) hi
      exact (show (⟨q,hq⟩ : H) ∈ R i from j.symm ▸ Submodule.mem_top)
    intro r hr
    let s := {i | G.right i (vecMulVec x w.val) = 0}
    have b : mask G D T s a w.val = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr ⟨w.property,fun _ h => h⟩
    obtain ⟨b₁,hb⟩ := k s _ b ⟨r,hr⟩
    have e : (silent G T s).mkQ (vecMulVec r w.val - vecMulVec x b₁) = 0 := by
      rw [map_sub,sub_eq_zero]
      exact hb.symm
    exact ⟨b₁,(Submodule.Quotient.mk_eq_zero _).mp e⟩
  have cost := p.budget c
  rw [d] at cost
  have bound : rk (obstacle G x w.val) ≤ 3 := by omega
  have full : Q = ⊤ := o (.inr ()) (fixed_row p c d dim bound z hz)
  exact (show (⟨_,hv⟩ : H) ∈ Q from full.symm ▸ Submodule.mem_top)

end Rank41.Restriction

#print axioms Rank41.Restriction.ten_cost
