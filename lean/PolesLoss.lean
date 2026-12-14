import PolesGroup

/-! # A missing test determines one exceptional row -/

noncomputable section
namespace Rank41.Poles
open Module Matrix Rank41.Incidence Radial Motion Extn
variable {n : ℕ} {r : Radial n}


open Pencil Restriction

theorem test_pairing {C : Mat4} {v : V} (h : C ∈ tests r (group r v))
    {M : Mat4} (m : Respects r.F r.X M) (B : Mat4) :
    pairing C (M*B) = ∑ i : ↥(group r v),
      r.F.left i M * r.F.right i B * pairing (r.F.output i) C := by
  rw [← recover r.F r.correct M B,r.pair_out]
  let f := fun i => send r.F M B i * pairing (r.F.output i) C
  have k : ∑ i, f i = ∑ i ∈ group r v, f i := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    by_cases a : i ∈ r.I
    · simp [f,send_apply,m i (r.silent _ a)]
    by_cases n : r.F.right i = 0
    · simp [f,send_apply,n]
    have z : pairing (r.F.output i) C = 0 :=
      by_contradiction fun e => hi (on_group h a n e)
    simp [f,z]
  exact k.trans (Finset.sum_subtype (group r v) (fun _ => Iff.rfl) f)

theorem test_outer {C : Mat4} {v : V} (h : C ∈ tests r (group r v))
    (g : r.Covered) (nv : v ≠ 0) (nc : C ≠ 0) :
    ∃ c : V, c ≠ 0 ∧ C = vecMulVec c v := by
  obtain ⟨x,hx,nx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show perp r.y ≠ ⊥ by
      intro e
      have a := perp_dim r.g.toFrame.right_ne
      rw [e,finrank_bot] at a
      contradiction)
  obtain ⟨w,hw⟩ := normalized_dot nx
  obtain ⟨u,hu⟩ := normalized_dot nv
  have z : restrictY v C = 0 := by
    apply LinearMap.ext
    intro y
    change C *ᵥ y.val = 0
    apply dot_tests
    intro a
    have k := test_pairing h (r.surface_off g w a) (vecMulVec x y.val)
    rw [r.surface_mul _ _ _ (by rw [vecMul_vecMulVec,
      show r.y ⬝ᵥ x = 0 from hx,zero_smul]),vecMul_vecMulVec,dotProduct_comm w x,
      hw,one_smul,pairing_outer] at k
    rw [k]
    exact Finset.sum_eq_zero fun i _ => by
      rw [(mem_group.mp i.property).2.2 x _ y.property,mul_zero,zero_mul]
  have e := recover_outer hu z
  exact ⟨_,fun t => nc (e.trans (by rw [t,zero_vecMulVec])),e⟩

theorem Contact.loss {u : r.pairSpace} {b z : V} (p : Contact r b u)
    (size : n ≤ 40) (two : r.I.card = 2) (o : RowsOpen r.F z)
    (k : z ∈ domain r.y b) (bad : ¬Function.Surjective (syn r u)) :
    rk (syn r u) = 15 ∧ ∃ v c : V, v ≠ 0 ∧ c ≠ 0 ∧
      vecMulVec c v ∈ tests r (group r v) ∧
      vecMulVec c v ∈ testsOn r.F (hidden r u) := by
  have low := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr
    (show LinearMap.range (syn r u) ≠ ⊤ from fun e => bad (LinearMap.range_eq_top.mp e)))
  rw [finrank_top,dimM] at low
  change rk (syn r u) < 16 at low
  have a := syn_dim u
  obtain ⟨C,hC,nC⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show testsOn r.F (hidden r u) ≠ ⊥ by
      intro e
      rw [e,finrank_bot] at a
      omega)
  have m := rowChoice_spec hC nC
  have s : testsOn r.F (hidden r u) ≤ tests r (group r (rowChoice r.F (hidden r u))) := by
    intro D h i hi
    apply h
    intro e
    apply hi
    rw [in_ground]
    by_cases b : i ∈ r.I
    · exact Or.inl b
    by_cases n : r.F.right i = 0
    · exact Or.inr (Or.inl n)
    exact Or.inr (Or.inr (mem_group.mpr ⟨b,n,p.fixed m o k e b⟩))
  have l := (Submodule.finrank_mono s).trans (tests_small size two m.1)
  obtain ⟨c,nc,eq⟩ := test_outer (s hC) p.cov m.1 nC
  exact ⟨by omega,_,c,m.1,nc,eq ▸ s hC,eq ▸ hC⟩

end Rank41.Poles

#print axioms Rank41.Poles.test_pairing
#print axioms Rank41.Poles.Contact.loss

