import SignalLaw

/-! # A uniform bound on multipliers with ordinary responses -/

noncomputable section
namespace Rank41.Radial
open Module Matrix Rank41.Incidence
variable {n : ℕ} (r : Radial n)

open Motion


theorem full_pattern (K : Submodule ℂ r.pairSpace) (d : 1 ≤ finrank ℂ K) :
    ∃ B ∈ K, B ≠ 0 ∧ ∀ A ∈ K, ∀ i, r.F.right i B.val = 0 → r.F.right i A.val = 0 := by
  have : Nontrivial K := finrank_pos_iff.mp (show 0 < finrank ℂ K from d)
  let L := fun i => LinearMap.ker (((r.F.right i).comp r.pairSpace.subtype).domRestrict K)
  let J := {i // L i ≠ ⊤}
  let H : Option J → Submodule ℂ K
    | none => ⊥
    | some i => L i.val
  have h (i) : H i ≠ ⊤ := by
    cases i with
    | none =>
      exact bot_ne_top
    | some j => exact j.property
  obtain ⟨B,hB⟩ := Submodule.exists_forall_notMem_of_forall_ne_top (M := ↥K) (K := ℂ) (ι := Option J) H h
  refine ⟨B.val,B.property,fun e => hB none (show B ∈ (⊥ : Submodule ℂ K) by rw [Submodule.mem_bot]; exact Subtype.ext e),?_⟩
  intro A ha i hi
  have he : L i = ⊤ := by
    by_contra hn
    exact hB (some ⟨i,hn⟩) hi
  exact (show (⟨A,ha⟩ : K) ∈ L i by rw [he]; trivial)

theorem signal_vanish (g : r.Covered) {b : V} {A : r.pairSpace} (h : A ∈ r.ordinary b)
    (t : T) : r.signal b (r.shot b A t) = 0 := by
  apply swap_rows (fun u => r.signal b (r.shot b A u)) _ t
  intro x y
  rw [← r.read_layer (r.ordinary_shot g h y),← r.read_layer (r.ordinary_shot g h x),
    shot_apply,shot_apply,decode_exchange]

theorem signal_onto (g : r.Covered) {b : V} (p : r.Normal b) :
    Function.Surjective ((r.signal b).domRestrict r.layer) := by
  obtain ⟨z,hy,hb⟩ := p.1
  intro u
  let B := vecMulVec z ((b ⬝ᵥ z)⁻¹ • u)
  have h : vecMul r.y B = 0 := by rw [show B = _ from rfl,vecMul_vecMulVec,hy,zero_smul]
  refine ⟨⟨send r.F r.X B,r.base_sub g ⟨_,h,rfl⟩⟩,?_⟩
  change r.signal b (send r.F r.X B) = u
  rw [r.base_signal g h,show B = _ from rfl,vecMul_vecMulVec,smul_inv_smul₀ hb]

theorem signal_bound (g : r.Covered) {b : V} (p : r.Normal b)
    {D : Submodule ℂ (Words n)} (h : D ≤ r.layer) (z : D ≤ LinearMap.ker (r.signal b)) :
    4 + finrank ℂ D ≤ finrank ℂ r.layer := by
  let L := (r.signal b).domRestrict r.layer
  have v : D ≤ (LinearMap.ker L).map r.layer.subtype :=
    fun w hw => ⟨⟨w,h hw⟩,z hw,rfl⟩
  have c := Submodule.finrank_mono v
  rw [Submodule.finrank_map_subtype_eq] at c
  have a := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (r.signal_onto g p),finrank_top,dimV] at a
  exact (Nat.add_le_add_left c 4).trans a.le

theorem ordinary_limit (g : r.Covered) (small : finrank ℂ r.layer ≤ 14)
    {b : V} (p : r.Normal b) (bq : r.Fluid b) (dim : 2 ≤ finrank ℂ (r.ordinary b)) :
    12 + finrank ℂ (r.ordinary b) ≤ finrank ℂ r.layer := by
  by_contra! d
  obtain ⟨B,hb,nb,s⟩ := r.full_pattern (r.ordinary b) (by omega)
  obtain ⟨W,hw,ne⟩ : ∃ W ∈ r.ordinary b, W ∉ Submodule.span ℂ {B} := by
    by_contra! bad
    have e : r.ordinary b ≤ Submodule.span ℂ {B} := fun x hx => bad x hx
    have c := Submodule.finrank_mono e
    rw [finrank_span_singleton nb] at c
    omega
  have nw : W ≠ 0 := by rintro rfl; exact ne (Submodule.zero_mem _)
  have inj : Function.Injective (r.shot b W) :=
    (injective_iff_map_eq_zero _).mpr fun _ h =>
      r.faithful p (r.pair_le W.property) (fun e => nw (Subtype.ext e)) h
  have combos (c : ℂ) : Function.Injective (r.shot b B - c • r.shot b W) := by
    have ne' : B - c • W ≠ 0 := by
      intro eq
      have z := sub_eq_zero.mp eq
      have nc : c ≠ 0 := by rintro rfl; exact nb (z.trans (zero_smul _ _))
      exact ne (Submodule.mem_span_singleton.mpr ⟨c⁻¹,by rw [z,inv_smul_smul₀ nc]⟩)
    apply (injective_iff_map_eq_zero _).mpr
    intro t e
    by_contra nt
    apply ne'
    apply r.fan_inj p nt
    rw [map_sub,map_smul,map_zero,fan_apply,fan_apply]
    exact e
  have law : CrossLaw (r.shot b B) (r.shot b W) := by
    intro u v x y a l i
    apply sub_eq_zero.mp
    exact r.joint_zero g p d (fun A h => signal_law g bq h (s _ h) a l i)
  have low := matched _ _ inj combos law
  have sub (A : r.pairSpace) (h : A ∈ r.ordinary b) :
      LinearMap.range (r.shot b A) ≤ r.layer ⊓ LinearMap.ker (r.signal b) := by
    rintro _ ⟨t,rfl⟩
    exact ⟨r.ordinary_shot g h t,r.signal_vanish g h t⟩
  have e := sup_le (sub B hb) (sub W hw)
  have high := r.signal_bound g p (e.trans inf_le_left) (e.trans inf_le_right)
  omega

end Rank41.Radial

#print axioms Rank41.Radial.ordinary_limit
