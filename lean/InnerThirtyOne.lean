import ThreeCompletion
import SectionLimit

/-! # The inner-three lower bound -/

noncomputable section
namespace Rank41.Three
open Module Matrix Rank41.Incidence

open CoefficientRankSum RectangularCompletion

open Restriction Pencil Filter Topology


theorem spare (k : V) : ∃ d : LabelRead, d ≠ 0 ∧ (entries d).rank ≤ 1 ∧
    ∀ b : V, d (vecMulVec k b) = 0 := by
  obtain ⟨u,h,_,_,n⟩ := common_zero_three (dotLeft k) 0 0
  let d := pairing (vecMulVec u u)
  have eq : entries d = vecMulVec u u := entries_pairing _
  refine ⟨d,fun t => vecMulVec_ne_zero n n (eq.symm.trans (t ▸ map_zero entries)),
    by rw [eq]; exact Matrix.rank_vecMulVec_le _ _,?_⟩
  intro b
  rw [read_outer,eq,outer_apply,dotProduct_smul,show k ⬝ᵥ u = 0 from h,smul_zero]

def lineIndex (e : Label ≃ Fin 50) : (Fin 4 × Fin 4) ↪ Fin 50 where
  toFun p := e (.inr (.inl p))
  inj' := fun _ _ h => Sum.inl.inj (Sum.inr.inj (e.injective h))

def lineSet (e : Label ≃ Fin 50) := Finset.univ.map (lineIndex e)

theorem line_card (e : Label ≃ Fin 50) : (lineSet e).card = 16 := by simp [lineSet]

theorem on_line (e : Label ≃ Fin 50) (p : Fin 4 × Fin 4) :
    e (.inr (.inl p)) ∈ lineSet e := Finset.mem_map.mpr ⟨p,Finset.mem_univ _,rfl⟩

theorem off_line (e : Label ≃ Fin 50) (j : Fin 4) :
    e (.inr (.inr j)) ∉ lineSet e := by
  intro h
  obtain ⟨p,_,u⟩ := Finset.mem_map.mp h
  have l := e.injective u
  cases l

theorem extra_out (G : Square ℂ (Fin 30)) (β k : V) (d : LabelRead)
    (e : Label ≃ Fin 50) (w : V) :
    let z : Label → ℂ := Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) w)
    out ((extended G β k d).reindex e.symm) (z ∘ e.symm) = vecMulVec k w := by
  intro z
  let f := fun i => z i • (extended G β k d).output i
  change (∑ i, f (e.symm i)) = _
  rw [e.symm.sum_comp f,Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp only [f,z,extended,Sum.elim_inl,Sum.elim_inr,zero_smul,Finset.sum_const_zero,zero_add]
  ext a b
  simp [Matrix.sum_apply,vecMulVec_apply,Pi.single_apply,mul_comm]

theorem patched (G : Square ℂ (Fin 30)) {β k : V} (h : β ⬝ᵥ k = 1)
    (c : CorrectOn G (columnsIn (perp β))) (e : Label ≃ Fin 50) :
    ∃ F, Patch F (lineSet e) β k := by
  obtain ⟨d,nd,rd,zd⟩ := spare k
  let R := extended G β k d
  let F := R.reindex e.symm
  have f (p) : F.left (e p) = R.left p := by simp [F,Formula.reindex]
  refine ⟨F,?_,h,?_,?_,?_⟩
  · intro A B
    unfold F
    rw [Formula.eval_reindex]
    exact extends_three G _ _ d h c A B
  · intro i hi B hb
    obtain ⟨p,_,rfl⟩ := Finset.mem_map.mp hi
    change F.left (e (.inr (.inl p))) B = 0
    rw [f]
    change vecMul β B p.1 = 0
    have t : vecMul β B = 0 := by
      apply dot_tests
      intro a
      rw [dotProduct_comm,← dotProduct_mulVec]
      exact hb a
    rw [t]; rfl
  · intro i hi b
    obtain ⟨i,rfl⟩ := e.surjective i
    rw [f]
    rcases i with i | (p|j)
    · change (reflect G.transpose).left i (post (projectMatrix β k) (vecMulVec k b)) = _
      rw [skip _ _ _ h,map_zero]
    · exact (hi (on_line e p)).elim
    · exact zd b
  intro w
  refine ⟨_,extra_out G β k d e w,?_⟩
  intro i m
  obtain ⟨i,rfl⟩ := e.surjective i
  simp only [Function.comp_apply,e.symm_apply_apply] at m
  rw [f]
  rcases i with i | (p|j)
  · exact (m rfl).elim
  · exact (m rfl).elim
  · exact ⟨off_line e j,nd,rd⟩

theorem no_thirty : ¬ Thirty := by
  rintro ⟨G,D,h,c⟩
  have d := ann_dim D
  have z : ann D ≠ ⊥ := by
    intro e
    rw [e,finrank_bot,h] at d
    contradiction
  obtain ⟨β,m,n⟩ := Submodule.exists_mem_ne_zero_of_ne_bot z
  have sub : D ≤ perp β := fun _ w => ann_iff.mp m _ w
  have eq := Submodule.eq_of_le_of_finrank_le sub (by rw [perp_dim n,h])
  rw [eq] at c
  obtain ⟨k,hk⟩ := normalized_dot n
  let e : Label ≃ Fin 50 := Fintype.equivFinOfCardEq (by simp [Label])
  obtain ⟨F,t⟩ := patched G hk c e
  have l := t.bound (by decide)
  rw [line_card] at l
  omega

end Rank41.Three

#print axioms Rank41.Three.no_thirty
