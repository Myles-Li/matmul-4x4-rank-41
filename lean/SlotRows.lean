import SlotDim

/-! # A one-dimensional excess gives ordinary responses everywhere -/

noncomputable section
namespace Rank41.Radial
open Module Matrix Rank41.Incidence
variable {n : ℕ} (r : Radial n)

open Motion


theorem slot_image (g : r.Covered) (one : finrank ℂ r.simult ≤ finrank ℂ r.layer + 1)
    {b : V} {B : r.pairSpace} (h : B ∈ r.onPlane b) (u : B ∉ r.ordinary b) :
    r.layer ⊔ LinearMap.range (r.shot b B) = r.simult := by
  apply Submodule.eq_of_le_of_finrank_le (sup_le r.layer_sub (r.shot_simult g h))
  have l : r.layer < r.layer ⊔ LinearMap.range (r.shot b B) := by
    apply lt_of_le_of_ne le_sup_left
    intro e
    apply u
    exact (r.ordinary_iff g).mpr ⟨h,fun t => ((sup_eq_left.mp e.symm) ⟨t,rfl⟩)⟩
  exact one.trans (Submodule.finrank_lt_finrank_of_lt l)

theorem slot_rows (g : r.Covered) (one : finrank ℂ r.simult ≤ finrank ℂ r.layer + 1)
    {b : V} (large : finrank ℂ (r.ordinary b) + finrank ℂ r.simult <
      finrank ℂ (r.onPlane b) + finrank ℂ r.layer)
    {w : Words n} (h : w ∈ r.simult) (a : V) :
    ∃ v, r.decode (r.surface b a) w = vecMulVec a v := by
  let t : T := (a,0,0)
  obtain ⟨B,hb,no,m⟩ := r.at_slot g large t
  have z := r.slot_zero g (by omega) hb m
  have s := r.slot_image g one hb no
  have d : w ∈ r.layer ⊔ LinearMap.range (r.shot b B) := by rwa [s]
  obtain ⟨u,hu,_,⟨v,rfl⟩,rfl⟩ := Submodule.mem_sup.mp d
  refine ⟨r.signal b u,?_⟩
  have q := r.read_panel h b t
  change r.decode (r.surface b t.1) _ = _
  rw [← q,map_add,r.read_layer hu,shot_apply,decode_exchange,← r.shot_apply b B t,
    r.read_layer m,z,vecMulVec_zero,add_zero]

theorem outer_linear (L : V →ₗ[ℂ] Mat4) (h : ∀ a, ∃ u, L a = vecMulVec a u) :
    ∃ v, ∀ a, L a = vecMulVec a v := by
  obtain ⟨v,hv⟩ := h unit0
  refine ⟨v,fun a => ?_⟩
  obtain ⟨u,hu⟩ := h a
  obtain ⟨w,hw⟩ := h (a + unit0)
  rw [map_add,hu,hv,add_vecMulVec] at hw
  have eq : vecMulVec a (u-w) = vecMulVec unit0 (w-v) := by
    rw [vecMulVec_sub,vecMulVec_sub]
    exact sub_eq_sub_iff_add_eq_add.mpr (hw.trans (add_comm _ _))
  by_cases q : u-w = 0
  · rw [q,vecMulVec_zero,eq_comm,vecMulVec_eq_zero] at eq
    have eq' := eq.resolve_left (show unit0 ≠ 0 by simp [unit0])
    rw [hu,sub_eq_zero.mp q,sub_eq_zero.mp eq']
  obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp (column_ray eq q)
  rw [← ht,map_smul,hv,smul_vecMulVec]

def sweep (b : V) (w : Words n) : V →ₗ[ℂ] Mat4 :=
  (LinearMap.applyₗ w).comp (r.readOut.comp (r.surface b))

theorem local_normal (g : r.Covered) (one : finrank ℂ r.simult ≤ finrank ℂ r.layer + 1)
    {b : V} (large : finrank ℂ (r.ordinary b) + finrank ℂ r.simult <
      finrank ℂ (r.onPlane b) + finrank ℂ r.layer)
    {w : Words n} (h : w ∈ r.simult) (a : V) :
    r.decode (r.surface b a) w = vecMulVec a (r.signal b w) := by
  obtain ⟨v,hv⟩ := outer_linear (r.sweep b w) (r.slot_rows g one large h)
  rw [r.signal_of (b := b) (w := w) (v := v) hv]
  exact hv a

def see (a : V) (w : Words n) : V →ₗ[ℂ] Mat4 :=
  (LinearMap.applyₗ w).comp (r.readOut.comp (r.adjust.comp (rowOuter a)))

def deviate (a : V) (w : Words n) : V →ₗ[ℂ] Mat4 :=
  r.see a w - (rowOuter a).comp ((probe (LinearMap.proj 0)).comp (r.see unit0 w))

theorem deviate_zero {a b : V} {w : Words n} : r.deviate a w b = 0 ↔
    r.decode (r.surface b a) w = vecMulVec a (r.signal b w) :=
  sub_eq_zero

theorem outside_layer (s : r.layer ≠ r.simult) :
    ∃ P : V → Prop, General P ∧ ∀ b, P b → ∃ w ∈ r.simult, ∃ a, r.deviate a w b ≠ 0 := by
  obtain ⟨w,hw,ne⟩ := SetLike.exists_of_lt (lt_of_le_of_ne r.layer_sub s)
  have ex : ∃ b a, r.deviate a w b ≠ 0 := by
    by_contra! e
    exact ne (r.layer_iff.mpr ⟨hw,fun b a => r.deviate_zero.mp (e b a)⟩)
  obtain ⟨b,a,h⟩ := ex
  have no : LinearMap.ker (r.deviate a w) ≠ ⊤ := by
    intro e
    exact h (show b ∈ LinearMap.ker (r.deviate a w) by rw [e]; trivial)
  exact ⟨_,proper _ no,fun _ q => ⟨w,hw,a,q⟩⟩

end Rank41.Radial

#print axioms Rank41.Radial.outer_linear
#print axioms Rank41.Radial.local_normal
#print axioms Rank41.Radial.outside_layer
