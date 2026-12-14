import CubCosts
import ColumnExclusion

/-! # The two-dimensional support at a crossing -/

noncomputable section
namespace Rank41.Cub
open Module Matrix Rank41.Incidence
open CoefficientRankSum RectangularCompletion Restriction Pencil
open scoped Classical

variable {ι κ : Type} [Fintype ι] [Fintype κ]
    {F : Square ℂ ι} {G : Square ℂ κ} {D : Submodule ℂ V} {T : Submodule ℂ Mat4}

theorem fiber_pool (c : CorrectOn G T) {x : V} (nx : x ≠ 0) : fiber T x ≤ pool G := by
  obtain ⟨z,hz⟩ := normalized_dot nx
  intro w hw
  have k := pool_contains _ _ c ((mem_fiber _).mp hw) z
  rwa [vecMul_vecMulVec,dotProduct_comm,hz,one_smul] at k

theorem projected_block (c : CorrectOn G T) {m : ℕ}
    (l : ∀ x ∈ D, m ≤ finrank ℂ (fiber T x))
    (d : finrank ℂ (pool G) ≤ m) :
    ∀ x ∈ D, ∀ w ∈ pool G, vecMulVec x w ∈ T := by
  intro x hx w hw
  by_cases nx : x = 0
  · rw [nx,zero_vecMulVec]
    exact T.zero_mem
  exact (Submodule.eq_of_le_of_finrank_le (fiber_pool c nx) (d.trans (l _ hx))).ge hw

theorem narrow_count {a b t k e : ℕ} (l : OriginalTable t a) (r : OriginalTable k b)
    (sm : 2 ≤ e) (big : e ≤ 4) (u : 2*e ≤ t) (v : 6 ≤ k+e)
    (ta : t ≤ 8) (tb : k ≤ 8) (lo : 17 ≤ a) (tot : a+b ≤ 24+t+k) :
    e = 4 ∨ e = 3 ∧ a ≤ 21 := by
  unfold OriginalTable Table at *
  omega

theorem narrow [DecidableEq ι] (h : Correct F) (n : Fintype.card ι ≤ 40)
    (s : Finset ι) (p : finrank ℂ (ground F s) = 2)
    {e : ℕ} (sm : 2 ≤ e) (big : e ≤ 4)
    (u : ∀ x ∈ ground F s, e ≤ finrank ℂ (fiber (freeInputs F s) x))
    (v : 6 ≤ finrank ℂ (opposite F s) + e) :
    ∃ H : Submodule ℂ V, 3 ≤ finrank ℂ H ∧
      ∀ x ∈ ground F s, ∀ w ∈ H, vecMulVec x w ∈ freeInputs F s := by
  obtain ⟨a,b,L,R,c,f,j,k,x,y⟩ := two_crops h (ground F s) s
  have q := ann_dim (ground F s)
  rw [p] at q
  have d : finrank ℂ (ann (ground F s)) = 2 := Nat.add_left_cancel q
  have A := original_costs h n j c p (iso_le _ _ _)
  have B := original_costs (transpose_correct h) n k f d (iso_le _ _ _)
  have t := isolated_dim F (ground F s) s
  have o := isolated_dim F.transpose (ann (ground F s)) sᶜ
  have C := s.card_compl_add_card
  have full := family_columns p u
  rw [iso_ground,p] at t
  rw [iso_ground] at c A
  rw [d] at o
  rw [Fintype.card_fin] at A B
  have low := plane_seventeen h n j c p (all_columns _) (fun z hz => sm.trans (u z hz))
  rw [Fintype.card_fin] at low
  unfold opposite other at v
  rcases narrow_count A B sm big full v (by omega) (by omega) low (by omega) with eq | ⟨eq,high⟩
  · have cov := Submodule.eq_of_le_of_finrank_le (all_columns (freeInputs F s))
      (by rw [columns_dim,p]; omega)
    exact ⟨⊤,by rw [finrank_top,dimV]; decide,fun _ hx _ _ => cov.ge (outer_columns hx _)⟩
  subst e
  have m := (family_cost c p.ge (fun z hz => sm.trans (u _ hz))).2 u
  have g := output_floor L
  have w := block_bound _ _ _ (all_columns _) (pool_contains _ _ c)
  rw [Fintype.card_fin,p] at m
  rw [p] at w
  exact ⟨pool L,by omega,projected_block c u (by omega)⟩

variable {r : Radial 40} {z : perp r.y} {u v : V}

theorem opposite_bound (al : r.Aligned z u v) (c : r.Covered)
    (d : finrank ℂ r.simult = 16) :
    6 ≤ finrank ℂ (LinearMap.range (r.secondOf z u)) + finrank ℂ (opposite r.F (r.missing z u)) := by
  let : AddCommGroup (r.Γ z u) := Module.addCommMonoidToAddCommGroup ℂ
  let L := trMat.comp (r.firstOf z u)
  have j : Function.Injective L := fun _ _ h => r.first_inj _ _ (Matrix.transpose_injective h)
  refine (r.graph_large c d.le al).trans (Radial.second_bound L (r.secondOf z u) j _ ?_)
  intro a ha
  have m (i) (hi : i ∉ r.missing z u) : r.F.left i (r.firstOf z u a) = 0 := by
    have w := r.word_eq z u a
    rw [ha,map_zero] at w
    by_cases e : i ∈ r.I
    · exact Radial.loses a.val.1 _ (r.silent i e)
    exact (mul_eq_zero.mp (congrFun w i)).resolve_right
      (fun t => hi ((r.missing_iff i).mpr ⟨t,e⟩))
  rw [opposite,other,isolated_iff]
  refine ⟨kill_ground r.F _ r.correct m,?_⟩
  intro i hi
  change r.F.left i (r.firstOf z u a).transpose.transpose = 0
  rw [transpose_transpose,m i (Finset.mem_compl.mp hi)]

set_option maxHeartbeats 800000 in
theorem narrow_at (g : r.Rich) (o : Generic r.F r.y)
    (d : finrank ℂ r.simult = 16) (al : r.Aligned z u v)
    (nz : z ≠ 0) (nu : u ≠ 0) (p : finrank ℂ D = 2)
    (l : ground r.F (r.missing z u) ≤ D) :
    ∃ H : Submodule ℂ V, 3 ≤ finrank ℂ H ∧
      ∀ x ∈ D, ∀ w ∈ H, vecMulVec x w ∈ freeInputs r.F (r.missing z u) := by
  let s := r.missing z u
  let T := freeInputs r.F s
  let e := finrank ℂ (fiber T z.val)
  have lo : 2 ≤ e := r.two_in_fiber nz nu al
  have hi : e ≤ 4 := (fiber T z.val).finrank_le.trans dimV.le
  have zv : z.val ≠ 0 := fun a => nz (Subtype.ext a)
  obtain ⟨w,nw,t⟩ := second_fiber g.reg s zv
  have hz := has_column ((by decide : 0 < 2).trans_le lo)
  have hw := has_column ((by decide : 0 < 2).trans_le (lo.trans t))
  obtain ⟨q,b⟩ := two_carrier hz hw zv (not_ray z.property nw)
  have eq := Submodule.eq_of_le_of_finrank_le l (p.le.trans (q.ge.trans (Submodule.finrank_mono b)))
  rw [← eq] at p ⊢
  have small := ground_small _ hz zv z.property hw nw p
  have land (a) : r.secondOf z u a ∈ T := r.missing_word _ _ (r.word_eq z u a).symm
  let : AddCommGroup (r.Γ z u) := Module.addCommMonoidToAddCommGroup ℂ
  have lim := ray_rank (r.secondOf z u) zv land
    (fun a t => small ⟨all_columns _ (land a) t,hitsY a.val.2.property t⟩)
  have j := opposite_bound al g.strong.cov d
  refine narrow r.correct (by simp) s p lo hi (o.full s p.ge ?_) ?_
  · intro x hx
    obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp (small hx)
    exact Submodule.finrank_mono (show fiber T z.val ≤ fiber T (t • z.val) from by
      intro w hw
      rw [mem_fiber,smul_vecMulVec]
      exact T.smul_mem _ hw)
  rw [Nat.add_comm]
  apply le_trans j
  exact Nat.add_le_add lim le_rfl

end Rank41.Cub

#print axioms Rank41.Cub.opposite_bound
#print axioms Rank41.Cub.narrow_at
