import ExtnCollapse

/-! # Independence of both response classes at simultaneous dimension fourteen -/

noncomputable section
namespace Rank41.Extn
open Module Matrix Rank41.Incidence Radial Motion Pencil Filter
variable {n : ℕ} (r : Radial n)

theorem no_single (s : Single r) (g : r.Covered) (p : ¬ r.HasPair)
    (d : finrank ℂ r.simult = 14) (l : finrank ℂ r.E + 2 ≤ finrank ℂ r.pairSpace) :
    False := by
  obtain ⟨P,hP,k⟩ := s.open_some d
  obtain ⟨W,hW,m⟩ := normal_general r hP
  obtain ⟨H,hH,q⟩ := s.flows_general g hW
  obtain ⟨a,b,hb,nb,tr,f,u⟩ := faithful_line r g p hH
  have two (w) : 2 ≤ finrank ℂ (r.onPlane w) := by
    have e := r.dim_onPlane w
    omega
  have get (w) (hw : H w) :
      ∃ M : firstDomain r, M ≠ 0 ∧ ∀ A ∈ r.onPlane w, product r M A ∈ s.hidden := by
    obtain ⟨w',flow⟩ := q w hw
    obtain ⟨pw,n⟩ := m w w'
    exact s.hide g n (k w pw) flow d (two w)
  have ne : s.hidden ≠ ⊥ := by
    intro e
    obtain ⟨M,nm,x⟩ := get b hb
    obtain ⟨B,hB,nB,_⟩ := r.full_pattern _ ((show 1 ≤ 2 by decide).trans (two b))
    exact f M nm B nB hB (show product r M B ∈ (⊥ : Submodule ℂ (Words n)) by
      rw [← e]; exact x _ hB)
  apply no_fixed_target (rows r) (0 : V →ₗ[ℂ] firstDomain r →ₗ[ℂ] ℂ)
    (product r) s.hidden ne a b
  · intro B ha hb'
    exact transverse_zero r p nb tr hb' ha
  · intro w hw M nM _ B nB hB
    rcases hw with rfl|⟨t,rfl⟩
    · exact f M nM B nB hB
    exact u t M nM B nB hB
  · filter_upwards [general_plus hH hb a] with t ht
    obtain ⟨M,nM,e⟩ := get _ ht
    exact ⟨(s.hidden_dim g d).trans (two _),M,nM,rfl,e⟩

def Independent (b : V) := ∀ w ∈ r.simult, response r b w = 0 → w ∈ r.realWords

theorem independent_general (g : r.Covered) (p : ¬ r.HasPair)
    (d : finrank ℂ r.simult = 14) (l : finrank ℂ r.E + 2 ≤ finrank ℂ r.pairSpace) :
    ∃ P : V → Prop, General P ∧ ∀ b, P b → Independent r b := by
  let P := fun b => 2 ≤ rk (restricted r b)
  have ne : ∃ b, P b := by
    by_contra! h
    have k (b) : rk (restricted r b) ≤ 1 := Nat.le_of_lt_succ (Nat.lt_of_not_ge (h b))
    obtain ⟨s⟩ := get_single r d (no_noise r g p d.le l) k
    exact no_single r s g p d l
  have gen : General P := by
    refine ⟨ne,?_⟩
    intro b hb c
    filter_upwards [keep_rank (restricted r b) (restricted r c)] with t ht
    change 2 ≤ rk (restricted r (c - t • b))
    rw [map_sub,map_smul]
    exact le_trans hb ht
  refine ⟨P,gen,?_⟩
  intro b hb
  let W := (LinearMap.ker (restricted r b)).map r.simult.subtype
  have sub : r.realWords ≤ W := fun w hw => ⟨⟨w,r.real_sub hw⟩,
    (in_layer r (r.real_sub hw)).mp (r.base_sub g hw) b,rfl⟩
  have eq : r.realWords = W := by
    apply Submodule.eq_of_le_of_finrank_le sub
    unfold W
    rw [Submodule.finrank_map_subtype_eq,r.dim_real]
    have v := (restricted r b).finrank_range_add_finrank_ker
    change 2 ≤ finrank ℂ (LinearMap.range (restricted r b)) at hb
    omega
  intro w hw e
  exact eq.ge ⟨⟨w,hw⟩,e,rfl⟩

end Rank41.Extn

#print axioms Rank41.Extn.independent_general
