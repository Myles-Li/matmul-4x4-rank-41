import AnchorCriterion

/- The output space can be read in any cyclic orientation by the trace pairing. -/
namespace Rank47Anchors
open OMA.S_aist_rank_4x4_matrix_multiplication_char0
open Module Submodule Set

def HiddenCriterion : Prop :=
  ∃ t : Finset V, t.card ≤ 36 ∧ (↑t : Set V) ⊆ products ∧
    let U := span ℚ (↑t : Set V)
    let W := S ⊔ U
    5 ≤ finrank ℚ (S ⊓ U : Submodule ℚ V) ∧
    span ℚ (products ∩ (W : Set V)) = W

private theorem grow (h : Criterion) (n : ℕ) (hn : n ≤ 16) :
    ∃ t : Finset V, t.card ≤ 31+n ∧ (↑t : Set V) ⊆ products ∧
      n ≤ finrank ℚ (S ⊓ span ℚ (↑t : Set V) : Submodule ℚ V) ∧
      let W := S ⊔ span ℚ (↑t : Set V)
      span ℚ (products ∩ (W : Set V)) = W := by
  classical
  induction n with
  | zero =>
    obtain ⟨t,hc,ht,he⟩ := h
    exact ⟨t,hc,ht,Nat.zero_le _,he⟩
  | succ n ih =>
    obtain ⟨t,hc,ht,hd,he⟩ := ih (by omega)
    let U := span ℚ (↑t : Set V)
    let W := S ⊔ U
    change span ℚ (products ∩ (W : Set V)) = W at he
    change n ≤ finrank ℚ (S ⊓ U : Submodule ℚ V) at hd
    by_cases hu : S ≤ U
    · exact ⟨t, by omega, ht, by change _ ≤ finrank ℚ (S ⊓ U : Submodule ℚ V)
                                 rw [inf_eq_left.mpr hu, output_dim]; exact hn, he⟩
    have hx : ¬ products ∩ (W : Set V) ⊆ (U : Set V) := by
      intro hsub
      have hw : W ≤ U := he ▸ (span_le.mpr hsub : span ℚ (products ∩ (W : Set V)) ≤ U)
      exact hu (le_sup_left.trans hw)
    obtain ⟨x, ⟨hp,hw⟩, hnU⟩ := Set.not_subset.mp hx
    let t' := insert x t
    let U' := span ℚ (↑t' : Set V)
    have le : U ≤ U' := span_mono (by simp [t'])
    have xmem : x ∈ U' := subset_span (by simp [t'])
    have lt : U < U' := lt_of_le_of_ne le (fun e => hnU (e.symm ▸ xmem))
    have same : S ⊔ U' = W := by
      refine le_antisymm (sup_le le_sup_left ?_) (sup_le_sup_left le _)
      simp only [U', t', Finset.coe_insert, Submodule.span_insert]
      exact sup_le (span_le.mpr (Set.singleton_subset_iff.mpr hw)) le_sup_right
    have : Module.Finite ℚ S := Module.Finite.span_of_finite ℚ (Set.finite_range output)
    have : Module.Finite ℚ U := Module.Finite.span_of_finite ℚ t.finite_toSet
    have : Module.Finite ℚ U' := Module.Finite.span_of_finite ℚ t'.finite_toSet
    have a := Submodule.finrank_lt_finrank_of_lt lt
    have b := Submodule.finrank_sup_add_finrank_inf_eq S U
    have c := Submodule.finrank_sup_add_finrank_inf_eq S U'
    rw [same] at c
    change finrank ℚ W + _ = _ at b
    refine ⟨t', (Finset.card_insert_le x t).trans (by omega), ?_, ?_, ?_⟩
    · simpa [t'] using Set.insert_subset hp ht
    · change n+1 ≤ finrank ℚ (S ⊓ U' : Submodule ℚ V)
      omega
    · change span ℚ (products ∩ ((S ⊔ U' : Submodule ℚ V) : Set V)) = S ⊔ U'
      rw [same, he]

theorem hidden_iff : HasRankDecomposition 47 ↔ HiddenCriterion := by
  classical
  constructor
  · intro h
    exact grow (exact_criterion.mp h) 5 (by decide)
  · rintro ⟨t,hc,_,hd,he⟩
    let U := span ℚ (↑t : Set V)
    let W := S ⊔ U
    have : Module.Finite ℚ S := Module.Finite.span_of_finite ℚ (Set.finite_range output)
    have : Module.Finite ℚ U := Module.Finite.span_of_finite ℚ t.finite_toSet
    have dim : finrank ℚ W ≤ 47 := by
      have a : finrank ℚ U ≤ t.card := finrank_span_finset_le_card t
      have b := Submodule.finrank_sup_add_finrank_inf_eq S U
      rw [output_dim] at b
      change 5 ≤ finrank ℚ (S ⊓ U : Submodule ℚ V) at hd
      unfold W
      omega
    obtain ⟨u,hu,hs,hw⟩ := augment W (products ∩ (W : Set V)) he 47 ⊥ bot_le (by omega)
    have hz : (0 : V) ∈ products := ⟨0,0,by funext A B; simp [prodForm]⟩
    obtain ⟨f,hf,hl⟩ := pack hz u hu (hs.trans inter_subset_left)
    rw [bot_sup_eq] at hw
    exact (cover_iff 47).mpr ⟨f,hf,(le_sup_left : S ≤ W).trans (hw.ge.trans (span_mono hl))⟩

end Rank47Anchors


#print axioms Rank47Anchors.hidden_iff
