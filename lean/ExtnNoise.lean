import ExtnGeneric

/-! # The common kernel of all surface decoders is trivial

The moving factor argument also works at equality in the ordinary-word
bound. At each normal two multipliers give a quadratic match. Its first
variation would produce a nonzero matrix sending the whole ordinary
multiplier space into the fixed kernel.
-/

noncomputable section
namespace Rank41.Extn
open Module Matrix Rank41.Incidence Radial Motion Pencil Filter
variable {n : ℕ} (r : Radial n)

def noise := r.layer ⊓ ⨅ c, LinearMap.ker (r.signal c)

theorem noise_dim (g : r.Covered) :
    12 + finrank ℂ (noise r) ≤ finrank ℂ r.layer := by
  have sub : r.realWords ⊔ noise r ≤ r.layer := sup_le (r.base_sub g) inf_le_left
  have eq : r.realWords ⊓ noise r = ⊥ := by
    apply eq_bot_iff.mpr
    rintro w ⟨hw,_,k⟩
    change w ∈ ⨅ c, LinearMap.ker (r.signal c) at k
    simp only [Submodule.mem_iInf,LinearMap.mem_ker] at k
    exact r.separate_base g hw k
  have d := Submodule.finrank_sup_add_finrank_inf_eq r.realWords (noise r)
  rw [eq,finrank_bot,add_zero,r.dim_real] at d
  exact d.ge.trans (Submodule.finrank_mono sub)

theorem joint_bound (g : r.Covered) (sm : finrank ℂ r.simult ≤ 14)
    {b : V} (nrm : r.Normal b) {B W : r.pairSpace} (hb : B ∈ r.ordinary b)
    (hw : W ∈ r.onPlane b) :
    finrank ℂ (LinearMap.range (r.shot b B) ⊔ LinearMap.range (r.shot b W) :
      Submodule ℂ (Words n)) ≤ 10 := by
  let S := LinearMap.range (r.shot b B) ⊔ LinearMap.range (r.shot b W)
  have d := r.layer_low g
  have zero : S ⊓ r.layer ≤ LinearMap.ker (r.signal b) := by
    rintro x ⟨h,k⟩
    obtain ⟨_,⟨u,rfl⟩,_,⟨v,rfl⟩,rfl⟩ := Submodule.mem_sup.mp h
    have m := (r.layer.add_mem_iff_right (r.ordinary_shot g hb u)).mp k
    rw [LinearMap.mem_ker,map_add,r.signal_vanish g hb,r.slot_zero g (by omega) hw m,add_zero]
  have h := r.signal_bound g nrm inf_le_right zero
  have sub : S ⊔ r.layer ≤ r.simult :=
    sup_le (sup_le (r.shot_simult g hb.1) (r.shot_simult g hw)) r.layer_sub
  have v := Submodule.finrank_mono sub
  have t := Submodule.finrank_sup_add_finrank_inf_eq S r.layer
  change finrank ℂ S ≤ 10
  omega

theorem combination_inj {b : V} (nrm : r.Normal b) {B W : r.pairSpace}
    (nb : B ≠ 0) (ne : W ∉ Submodule.span ℂ {B}) (c : ℂ) :
    Function.Injective (r.shot b B - c • r.shot b W) := by
  have nz : B - c • W ≠ 0 := by
    intro eq
    have z := sub_eq_zero.mp eq
    have nc : c ≠ 0 := by rintro rfl; exact nb (z.trans (zero_smul _ _))
    exact ne (Submodule.mem_span_singleton.mpr ⟨c⁻¹,by rw [z,inv_smul_smul₀ nc]⟩)
  apply (injective_iff_map_eq_zero _).mpr
  intro t e
  by_contra nt
  apply nz
  apply r.fan_inj nrm nt
  rw [map_sub,map_smul,map_zero,fan_apply,fan_apply]
  exact e

theorem collect_noise (g : r.Covered) (sm : finrank ℂ r.simult ≤ 14)
    {b : V} (nrm : r.Normal b) (flow : r.Fluid b)
    (d : 2 ≤ finrank ℂ (r.onPlane b)) (o : 1 ≤ finrank ℂ (r.ordinary b)) :
    ∃ M : firstDomain r, M ≠ 0 ∧ ∀ A ∈ r.ordinary b, product r M A ∈ noise r := by
  obtain ⟨B,hb,nb,full⟩ := r.full_pattern _ o
  obtain ⟨W,hw,ne⟩ : ∃ W ∈ r.onPlane b, W ∉ Submodule.span ℂ {B} := by
    by_contra! bad
    have s : r.onPlane b ≤ Submodule.span ℂ {B} := fun x hx => bad x hx
    have c := Submodule.finrank_mono s
    rw [finrank_span_singleton nb] at c
    omega
  have nw : W ≠ 0 := by rintro rfl; exact ne (Submodule.zero_mem _)
  have inj : Function.Injective (r.shot b W) :=
    (injective_iff_map_eq_zero _).mpr fun _ h =>
      r.faithful nrm (r.pair_le W.property) (fun e => nw (Subtype.ext e)) h
  have bad : ¬ CrossLaw (r.shot b B) (r.shot b W) := by
    intro k
    have a := matched _ _ inj (combination_inj r nrm nb ne) k
    have c := joint_bound r g sm nrm hb hw
    omega
  unfold CrossLaw at bad
  push Not at bad
  obtain ⟨p,q,u,v,m,l,i,e⟩ := bad
  let t := coord i p • v + coord i v • p - (coord i u • q + coord i q • u)
  have pm : r.panel b t ∈ firstDomain r := by
    constructor
    · change r.A (r.panel b t) = 0
      rw [panel_apply,surface_apply,map_add,map_add,map_smul,map_smul,r.adjust_A,
        show r.A r.X = 0 from r.g.ax,show r.A r.P = 0 from r.pure.ap]
      simp
    · change r.N (r.panel b t) = 0
      rw [panel_apply,surface_apply,map_add,map_add,map_smul,map_smul,r.adjust_N,
        show r.N r.X = 0 from r.g.nx,show r.N r.P = 0 from r.pure.np]
      simp
  have nt : t ≠ 0 := sub_ne_zero.mpr e
  refine ⟨⟨_,pm⟩,fun z => nt (r.panel_inj nrm.1 ?_),?_⟩
  · rw [map_zero]
    exact congrArg Subtype.val z
  intro A h
  refine ⟨r.ordinary_shot g h t,?_⟩
  change r.shot b A t ∈ ⨅ c, LinearMap.ker (r.signal c)
  simp only [Submodule.mem_iInf,LinearMap.mem_ker]
  exact fun c => signal_law g flow h (full A h) m l i c

def rows : V →ₗ[ℂ] r.pairSpace →ₗ[ℂ] r.E := r.pairedGrid.flip

def combined : V →ₗ[ℂ] r.pairSpace →ₗ[ℂ] (r.E × (V →ₗ[ℂ] r.layerQuot)) where
  toFun b := (rows r b).prod (r.layerFamily b)
  map_add' a b := by rw [map_add,map_add]; rfl
  map_smul' t a := by rw [map_smul,map_smul]; rfl

theorem combined_ker (b : V) : LinearMap.ker (combined r b) = r.ordinary b :=
  LinearMap.ker_prod _ _

theorem ordinary_large (g : r.Covered) (sm : finrank ℂ r.simult ≤ 14)
    (large : finrank ℂ r.E + 2 ≤ finrank ℂ r.pairSpace) (l : 13 ≤ finrank ℂ r.layer) :
    ∃ H : V → Prop, General H ∧ ∀ b, H b → 12 + finrank ℂ (noise r) ≤
      12 + finrank ℂ (r.ordinary b) ∧ 1 ≤ finrank ℂ (r.ordinary b) := by
  have one : finrank ℂ r.simult ≤ finrank ℂ r.layer + 1 := by omega
  have u := noise_dim r g
  by_cases e : r.layer = r.simult
  · refine ⟨_,general_all,fun b _ => ?_⟩
    have sub : r.onPlane b ≤ r.ordinary b := by
      intro B h
      apply (r.ordinary_iff g).mpr
      refine ⟨h,fun t => ?_⟩
      rw [e]
      exact r.shot_simult g h ⟨t,rfl⟩
    have t := Submodule.finrank_mono sub
    have j := r.dim_onPlane b
    rw [e] at u
    omega
  obtain ⟨P,hP,fail⟩ := r.outside_layer e
  refine ⟨P,hP,fun b hb => ?_⟩
  have q : finrank ℂ (r.onPlane b) + finrank ℂ r.layer ≤
      finrank ℂ (r.ordinary b) + finrank ℂ r.simult := by
    by_contra! ne
    obtain ⟨w,hw,a,ha⟩ := fail b hb
    exact ha (r.deviate_zero.mpr (r.local_normal g one ne hw _))
  have t := r.dim_onPlane b
  omega

theorem no_noise (g : r.Covered) (p : ¬ r.HasPair) (sm : finrank ℂ r.simult ≤ 14)
    (large : finrank ℂ r.E + 2 ≤ finrank ℂ r.pairSpace) :
    r.layer = r.realWords := by
  apply Eq.symm
  apply Submodule.eq_of_le_of_finrank_le (r.base_sub g)
  rw [r.dim_real]
  by_contra! l
  obtain ⟨P,hP,k⟩ := ordinary_large r g sm large l
  obtain ⟨H,hH,q⟩ := flowing r g hP
  obtain ⟨a,b,hb,nb,tr,f,u⟩ := faithful_line r g p hH
  have get (w) (hw : H w) :
      ∃ M : firstDomain r, M ≠ 0 ∧ ∀ A ∈ r.ordinary w, product r M A ∈ noise r := by
    obtain ⟨pw,n,m⟩ := q w hw
    have d := r.dim_onPlane w
    exact collect_noise r g sm n m (by omega) (k w pw).2
  have ne : noise r ≠ ⊥ := by
    intro e
    obtain ⟨M,nm,x⟩ := get b hb
    obtain ⟨B,hB,nB,_⟩ := r.full_pattern _ (k b (q b hb).1).2
    exact f M nm B nB hB.1 (show product r M B ∈ (⊥ : Submodule ℂ (Words n)) by
      rw [← e]; exact x _ hB)
  apply no_fixed_target (combined r) (0 : V →ₗ[ℂ] firstDomain r →ₗ[ℂ] ℂ)
    (product r) (noise r) ne a b
  · intro B ha hb'
    have ma : B ∈ r.ordinary a := (combined_ker r a) ▸ (LinearMap.mem_ker.mpr ha)
    have mb : B ∈ r.ordinary b := (combined_ker r b) ▸ (LinearMap.mem_ker.mpr hb')
    exact transverse_zero r p nb tr mb.1 ma.1
  · intro w hw M nM _ B nB hB
    have m : B ∈ r.ordinary w := (combined_ker r w) ▸ (LinearMap.mem_ker.mpr hB)
    rcases hw with rfl|⟨t,rfl⟩
    · exact f M nM B nB m.1
    exact u t M nM B nB m.1
  · filter_upwards [general_plus hH hb a] with t ht
    rw [combined_ker]
    obtain ⟨M,nM,e⟩ := get _ ht
    refine ⟨Nat.le_of_add_le_add_left (k _ (q _ ht).1).1,M,nM,rfl,?_⟩
    intro C hC
    apply e
    rw [← combined_ker]
    exact hC

end Rank41.Extn

#print axioms Rank41.Extn.no_noise
