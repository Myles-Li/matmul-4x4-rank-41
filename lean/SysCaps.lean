import SysEight
import CubEffective

/-! # Projection caps and a restriction opposite a set of essential labels -/

noncomputable section
namespace Rank41.Restriction
open Module Matrix Rank41.Incidence
open CoefficientRankSum RectangularCompletion Pencil
open scoped Classical

variable {ι κ : Type} [Fintype ι] [Fintype κ]
    {F : Square ℂ ι} {G : Square ℂ κ} {D H : Submodule ℂ V}
    {T : Submodule ℂ Mat4} {x y z w a b : V}

open Cub
variable [DecidableEq ι] {s : Finset ι} {v : V}

theorem hyperplane_projection (h : Correct F) (n : Fintype.card ι ≤ 40)
    (d : finrank ℂ H = 3) (s : Finset ι) (q : rk (visible F (ann H) s) ≤ 1) :
    s.card ≤ 24 := by
  by_contra! bad
  obtain ⟨u,l,k⟩ := Finset.exists_subset_card_eq (show 25 ≤ s.card from bad)
  obtain ⟨i,j,L,R,c,f,_,_,x,y⟩ := two_crops h (ann H) u
  have a := ann_dim H
  have b : finrank ℂ (ann H) = 1 := by omega
  have low := on_line c b (iso_le _ _ _)
  rw [ann_ann] at f x
  have high := nine_cost f d (iso_le _ _ _)
  have r := isolated_dim F (ann H) u
  have t := isolated_dim F.transpose H uᶜ
  rw [b] at r
  rw [d] at t
  rw [Fintype.card_fin] at low high
  have z := (smaller_mask l F (ann H)).trans q
  have w := u.card_compl_add_card
  omega

omit [DecidableEq ι] in
theorem wide_ground (h : Correct F) (n : Fintype.card ι ≤ 40)
    (d : finrank ℂ D = 3) (m : 11 ≤ s.card) (l : 7 ≤ finrank ℂ (isolated F D s)) :
    D ≤ ground F s := by
  let U := isolated F D s
  have co : carrier U ≤ D := carrier_le (iso_le _ _ _)
  have a : U ≤ freeInputs F s := fun B b => ((isolated_iff _ _ _ _).mp b).2
  have b : carrier U ≤ ground F s := carrier_le (a.trans (all_columns _))
  suffices p : 3 ≤ finrank ℂ (carrier U) from
    (Submodule.eq_of_le_of_finrank_le co (d.le.trans p)).ge.trans b
  have j : U ≤ isolated F (carrier U) s :=
    fun _ u => (isolated_iff _ _ _ _).mpr ⟨all_columns U u,a u⟩
  have w := l.trans (Submodule.finrank_mono j)
  have t := isolated_dim F (carrier U) s
  by_contra! no
  have e : finrank ℂ (carrier U) = 2 :=
    (show ∀ a b c : ℕ, 7 ≤ b → a+b = 4*c → c < 3 → c = 2 by intros; omega) _ _ _ w t no
  have k := (projection_bound h n e s).1 m
  rw [e] at t
  exact (show ∀ a b : ℕ, 7 ≤ b → a+b = 4*2 → 2 ≤ a → False by intros; omega) _ _ w t k

theorem output_kernel (h : Correct F) (nv : v ≠ 0) (l : perp v ≤ ground F s) :
    finrank ℂ (isolated (reflect F).transpose (directions F s v) sᶜ) ≤
      finrank ℂ (directions F s v) := by
  let K := directions F s v
  have up : (isolated (reflect F).transpose K sᶜ).map trMat ≤ other F (perp v) s := by
    rintro _ ⟨B,b,rfl⟩
    have a (i) (hi : i ∉ s) : F.left i B = 0 := by
      have z := ((isolated_iff _ _ _ B).mp b).2 i (Finset.mem_compl.mpr hi)
      change F.left i B.transpose.transpose = 0 at z
      rwa [transpose_transpose] at z
    rw [other,isolated_iff]
    refine ⟨(Restriction.off_iff _ _).mpr (fun x hx =>
      (Restriction.off_iff _ _).mp (kill_ground F s h a) _ (l hx)),?_⟩
    intro i hi
    change F.left i B.transpose.transpose = 0
    rw [transpose_transpose,a i (Finset.mem_compl.mp hi)]
  have q := Submodule.finrank_mono up
  rw [tr_dim,directions_dim F s nv] at q
  exact q

theorem three_price (h : Correct F) (n : Fintype.card ι ≤ 40)
    (e : Essential F s v) (m : 11 ≤ s.card) (l : 7 ≤ finrank ℂ (isolated F (perp v) s))
    (k : finrank ℂ (directions F s v) = 3) :
    16 ≤ s.card → 1 ≤ rk (visible (reflect F) (ann (directions F s v)) s) := by
  let K := directions F s v
  have q := output_kernel h e.nz (wide_ground h n (perp_dim e.nz) m l)
  have u : finrank ℂ K = 3 := k
  have a := ann_dim K
  have b : finrank ℂ (ann K) = 1 := by omega
  obtain ⟨r,G,c,d,_⟩ := crop (reflect_correct _ h) (ann K) s
  have w := on_line d b (iso_le _ _ _)
  have j := isolated_dim (reflect F) (ann K) s
  have i := isolated_dim (reflect F).transpose K sᶜ
  have p := s.card_compl_add_card
  rw [ann_ann] at c
  rw [b] at j
  rw [u] at i
  rw [Fintype.card_fin] at w
  change finrank ℂ (isolated (reflect F).transpose K sᶜ) ≤ finrank ℂ K at q
  change 16 ≤ s.card → 1 ≤ rk (visible (reflect F) (ann K) s)
  omega

end Rank41.Restriction

#print axioms Rank41.Restriction.hyperplane_projection
#print axioms Rank41.Restriction.three_price
