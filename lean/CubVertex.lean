import CubNarrow

/-! # Two rows on a common plane support force small restrictions of every read -/

noncomputable section
namespace Rank41.Cub
open Module Matrix Rank41.Incidence
open CoefficientRankSum RectangularCompletion Restriction Pencil
open scoped Classical

variable {r : Radial 40} {z : perp r.y} {u w v : V} {D : Submodule ℂ V}

theorem supported_sum {a b : V} {s : Finset (Fin 40)}
    (h : s ⊆ r.missing z a) (k : s ⊆ r.missing z b) (c : ℂ) :
    s ⊆ r.missing z (b - c • a) := by
  intro i hi
  obtain ⟨m,n⟩ := (r.missing_iff _).mp (k hi)
  have t := ((r.missing_iff _).mp (h hi)).1
  exact (r.missing_iff _).mpr ⟨by rw [vecMulVec_sub,vecMulVec_smul,map_sub,map_smul,
    t,m,smul_zero,sub_zero],n⟩

theorem pick_row (nu : u ≠ 0) (nw : w ∉ ray u)
    (a : u ∈ r.slots z) (b : w ∈ r.slots z) (i : Fin 40) (ni : i ∉ r.I) :
    ∃ x ∈ r.slots z, x ≠ 0 ∧ i ∈ r.missing z x ∧
      r.missing z u ∩ r.missing z w ⊆ r.missing z x := by
  by_cases hi : r.F.right i (vecMulVec z.val u) = 0
  · exact ⟨u,a,nu,(r.missing_iff _).mpr ⟨hi,ni⟩,Finset.inter_subset_left⟩
  let c := r.F.right i (vecMulVec z.val w) / r.F.right i (vecMulVec z.val u)
  refine ⟨w - c • u,(r.slots z).sub_mem b ((r.slots z).smul_mem _ a),
    fun e => nw (Submodule.mem_span_singleton.mpr ⟨c,(sub_eq_zero.mp e).symm⟩),
    (r.missing_iff _).mpr ⟨?_,ni⟩,supported_sum Finset.inter_subset_left Finset.inter_subset_right c⟩
  unfold c
  rw [vecMulVec_sub,vecMulVec_smul,map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ hi,sub_self]

theorem collect_rows (nu : u ≠ 0) (_nw : w ∉ ray u)
    (a : u ∈ r.slots z) (b : w ∈ r.slots z) :
    ∃ x ∈ r.slots z, x ≠ 0 ∧ r.missing z x = r.missing z u ∩ r.missing z w := by
  let H := ray u ⊔ ray w
  have l : H ≤ r.slots z := sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr a)
    ((Submodule.span_singleton_le_iff_mem _ _).mpr b)
  let f (i : Fin 40) := (r.F.right i).comp (rowOuter z.val)
  let T (i : Fin 40) := LinearMap.ker ((f i).domRestrict H)
  have p := Submodule.finrank_mono (show ray u ≤ H from le_sup_left)
  rw [show finrank ℂ (ray u) = 1 from finrank_span_singleton nu] at p
  obtain ⟨x,nx,m⟩ := general_vector p T
  refine ⟨x.val,l x.property,fun e => nx (Subtype.ext e),?_⟩
  ext i
  rw [Finset.mem_inter,r.missing_iff,r.missing_iff,r.missing_iff]
  constructor
  · rintro ⟨e,ni⟩
    have t : T i = ⊤ := m i e
    exact ⟨⟨show (⟨u,Submodule.mem_sup_left (in_ray _)⟩ : H) ∈ T i from t.symm ▸ Submodule.mem_top,ni⟩,
      ⟨show (⟨w,Submodule.mem_sup_right (in_ray _)⟩ : H) ∈ T i from t.symm ▸ Submodule.mem_top,ni⟩⟩
  rintro ⟨⟨e,ni⟩,k,_⟩
  have f0 : H ≤ LinearMap.ker (f i) := sup_le
    ((Submodule.span_singleton_le_iff_mem _ _).mpr e) ((Submodule.span_singleton_le_iff_mem _ _).mpr k)
  exact ⟨f0 x.property,ni⟩

theorem three_rows (g : r.Rich) (o : Generic r.F r.y)
    (d : finrank ℂ r.simult = 16) (nz : z ≠ 0)
    (nu : u ≠ 0) (nw : w ∉ ray u)
    (a : u ∈ r.slots z) (b : w ∈ r.slots z)
    (p : finrank ℂ D = 2) (l : ground r.F (r.missing z u ∩ r.missing z w) ≤ D)
    (i : Fin 40) (ni : i ∉ r.I) :
    ∃ H : Submodule ℂ V, 3 ≤ finrank ℂ H ∧
      ∀ x ∈ D, ∀ v ∈ H, vecMulVec x v ∈ freeInputs r.F (r.missing z u ∩ r.missing z w) ∧
        r.F.right i (vecMulVec x v) = 0 := by
  obtain ⟨x,hx,nx,k,t⟩ := pick_row nu nw a b i ni
  obtain ⟨y,al⟩ := r.slotmem.mp hx
  have c : freeInputs r.F (r.missing z x) ≤ freeInputs r.F (r.missing z u ∩ r.missing z w) :=
    fun _ j _ m => j _ (t m)
  have j := carrier_le (c.trans ((all_columns _).trans (show columnsIn _ ≤ columnsIn D from
    fun _ h v => l (h v))))
  obtain ⟨H,hH,R⟩ := narrow_at g o d al nz nx p j
  exact ⟨H,hH,fun z hz v hv => ⟨c (R z hz v hv),R z hz v hv i k⟩⟩

set_option maxHeartbeats 600000 in
theorem crossing_block (g : r.Rich) (o : Generic r.F r.y)
    (d : finrank ℂ r.simult = 16) (nz : z ≠ 0)
    (nu : u ≠ 0) (nw : w ∉ ray u)
    (a : u ∈ r.slots z) (b : w ∈ r.slots z)
    (p : finrank ℂ D = 2) (l : ground r.F (r.missing z u ∩ r.missing z w) ≤ D) :
    ∃ s : Finset (Fin 40), columnsIn D ≤ freeInputs r.F s ∧
      2 ≤ finrank ℂ (other r.F D s) := by
  obtain ⟨x,hx,nx,eq⟩ := collect_rows nu nw a b
  obtain ⟨y,al⟩ := r.slotmem.mp hx
  let s := r.missing z x
  let T := freeInputs r.F s
  have zv : z.val ≠ 0 := fun h => nz (Subtype.ext h)
  have lo := r.two_in_fiber nz nx al
  obtain ⟨q,nq,hq⟩ := second_fiber g.reg s zv
  have hz := has_column ((by decide : 0 < 2).trans_le lo)
  have hw := has_column ((by decide : 0 < 2).trans_le (lo.trans hq))
  obtain ⟨two,m⟩ := two_carrier hz hw zv (not_ray z.property nq)
  rw [← eq] at l
  have same : ground r.F s = D := Submodule.eq_of_le_of_finrank_le l
    (p.le.trans (two.ge.trans (Submodule.finrank_mono m)))
  have two' : finrank ℂ (ground r.F s) = 2 := same.symm ▸ p
  have small := ground_small _ hz zv z.property hw nq two'
  have land (j) : r.secondOf z x j ∈ T := r.missing_word _ _ (r.word_eq z x j).symm
  let : AddCommGroup (r.Γ z x) := Module.addCommMonoidToAddCommGroup ℂ
  have lim := ray_rank (r.secondOf z x) zv land
    (fun j t => small ⟨all_columns _ (land j) t,hitsY j.val.2.property t⟩)
  have k := (opposite_bound al g.strong.cov d).trans
    (Nat.add_le_add (lim.trans ((fiber T z.val).finrank_le.trans dimV.le)) le_rfl)
  change 6 ≤ 4 + finrank ℂ (other r.F (ground r.F s) s) at k
  rw [same] at k
  refine ⟨s,?_,by omega⟩
  have h : 4 ≤ finrank ℂ (fiber T z.val) := by
    by_contra! bad
    have dark : send r.F r.X (vecMulVec z.val x) = 0 := by
      funext i
      by_cases hi : i ∈ r.I
      · rw [send_apply,r.silent i hi,zero_mul]; rfl
      obtain ⟨H,t,uH⟩ := three_rows g o d nz nu nw a b p (by rwa [← eq]) i hi
      rw [← eq] at uH
      have sub : H ≤ fiber T z.val := fun v hv => (uH _ (same.le hz) v hv).1
      have j : H = fiber T z.val := Submodule.eq_of_le_of_finrank_le sub ((Nat.le_of_lt_succ bad).trans t)
      have h : x ∈ H := j.ge (show x ∈ fiber T z.val from
        fun _ r0 => ((r.missing_iff _).mp r0).1)
      rw [send_apply,(uH _ (same.le hz) _ h).2,mul_zero]
      rfl
    exact vecMulVec_ne_zero zv nx (r.xinj (dark.trans (map_zero _).symm))
  have all := o.full s two'.ge (m := 4) (by
    intro t ht
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp (small ht)
    exact h.trans (Submodule.finrank_mono (show fiber T z.val ≤ fiber T (c • z.val) from by
      intro v hv
      rw [mem_fiber,smul_vecMulVec]
      exact T.smul_mem _ hv)))
  have hi := family_columns two' all
  have sub : T ≤ columnsIn D := same ▸ all_columns T
  exact (Submodule.eq_of_le_of_finrank_le sub (by rw [columns_dim,p]; exact hi)).ge

end Rank41.Cub

#print axioms Rank41.Cub.three_rows
#print axioms Rank41.Cub.crossing_block
