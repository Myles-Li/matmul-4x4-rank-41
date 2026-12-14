import ExtnFive

/-! # A single class of nonphysical decoder responses

Measure a response modulo the physical maps sending a column a to a tensor
product with a fixed row. A family with rank one in this quotient and no
fixed common kernel must take values in a fixed line.
-/

noncomputable section
namespace Rank41.Extn
open Module Matrix Rank41.Incidence Radial Motion Pencil Filter
variable {n : ℕ} (r : Radial n)

variable {X Y Z : Type} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    [AddCommGroup Y] [Module ℂ Y] [AddCommGroup Z] [Module ℂ Z]

theorem same_line [FiniteDimensional ℂ Z] (A : X →ₗ[ℂ] Z) (small : rk A ≤ 1)
    {x : X} (h : A x ≠ 0) : LinearMap.range A = line (A x) := by
  apply Eq.symm
  apply Submodule.eq_of_le_of_finrank_le
  · exact (Submodule.span_singleton_le_iff_mem _ _).mpr ⟨x,rfl⟩
  exact small.trans (finrank_span_singleton h).ge

theorem fixed_image [FiniteDimensional ℂ Z] (A : Y →ₗ[ℂ] X →ₗ[ℂ] Z)
    (small : ∀ b, rk (A b) ≤ 1) (x₀ : X) (b₀ : Y) (nonzero : A b₀ x₀ ≠ 0)
    (z : X) (hz : A b₀ z = 0) (c : Y) (nz : A c z ≠ 0) :
    ∀ b x, A b x ∈ line (A b₀ x₀) := by
  have e := same_line _ (small b₀) nonzero
  have high : 1 ≤ rk (A b₀) := by rw [rk,e]; exact (finrank_span_singleton nonzero).ge
  have k (b) : A b z ∈ line (A b₀ x₀) := by
    rw [← e]
    apply vary_kernel _ _ _ hz
    apply Eventually.of_forall
    intro t
    rw [← map_smul,← map_sub]
    exact (small _).trans high
  have r (b) (nb : A b z ≠ 0) (x) : A b x ∈ line (A b₀ x₀) := by
    have m : LinearMap.range (A b) ≤ line (A b₀ x₀) := by
      rw [same_line _ (small b) nb]
      exact (Submodule.span_singleton_le_iff_mem _ _).mpr (k b)
    exact m ⟨_,rfl⟩
  intro b x
  by_cases q : A b z = 0
  · have u := r (b+c) (by rw [map_add,LinearMap.add_apply,q,zero_add]; exact nz) x
    rw [map_add,LinearMap.add_apply] at u
    exact ((line _).add_mem_iff_left (r _ nz x)).mp u
  exact r _ q x

abbrev Operator := V →ₗ[ℂ] Mat4


def responseAt (b : V) : Words n →ₗ[ℂ] Operator where
  toFun w := r.sweep b w - colOuter (r.signal b w)
  map_add' w z := by
    apply LinearMap.ext
    intro a
    change r.decode (r.surface b a) (w+z) - vecMulVec a (r.signal b (w+z)) =
      r.decode (r.surface b a) w - vecMulVec a (r.signal b w) +
      (r.decode (r.surface b a) z - vecMulVec a (r.signal b z))
    rw [map_add,map_add,vecMulVec_add]
    abel
  map_smul' t w := by
    apply LinearMap.ext
    intro a
    change r.decode (r.surface b a) (t • w) - vecMulVec a (r.signal b (t • w)) =
      t • (r.decode (r.surface b a) w - vecMulVec a (r.signal b w))
    rw [map_smul,map_smul,vecMulVec_smul,smul_sub]

def response : V →ₗ[ℂ] Words n →ₗ[ℂ] Operator where
  toFun := responseAt r
  map_add' b c := LinearMap.ext fun w =>
    LinearMap.ext fun a => (r.deviate a w).map_add b c
  map_smul' t b := LinearMap.ext fun w =>
    LinearMap.ext fun a => (r.deviate a w).map_smul t b

theorem response_apply (b a : V) (w : Words n) :
    response r b w a = r.decode (r.surface b a) w - vecMulVec a (r.signal b w) := rfl

def restricted : V →ₗ[ℂ] r.simult →ₗ[ℂ] Operator :=
  (LinearMap.lcomp ℂ Operator r.simult.subtype).comp (response r)

theorem in_layer {w : Words n} (h : w ∈ r.simult) :
    w ∈ r.layer ↔ ∀ b, response r b w = 0 := by
  rw [r.layer_iff]
  exact ⟨fun k b => LinearMap.ext fun a => sub_eq_zero.mpr (k.2 b a),
    fun k => ⟨h,fun b a => sub_eq_zero.mp (LinearMap.congr_fun (k b) a)⟩⟩

theorem plane_of_lines (sm : finrank ℂ r.simult = 14) (l : r.layer = r.realWords)
    (m : ∀ b, rk (restricted r b) ≤ 1) :
    ∃ T₀ : Operator, T₀ ≠ 0 ∧ ∀ b, ∀ w ∈ r.simult, response r b w ∈ line T₀ := by
  have ne : r.layer ≠ r.simult := by
    intro e
    rw [← e,l,r.dim_real] at sm
    contradiction
  obtain ⟨_,⟨⟨b,hb⟩,_⟩,fail⟩ := r.outside_layer ne
  obtain ⟨w,hw,a,ha⟩ := fail b hb
  have n : response r b w ≠ 0 := fun h => ha (LinearMap.congr_fun h a)
  let K := LinearMap.ker (restricted r b)
  obtain ⟨u,hu,hc⟩ : ∃ u : r.simult, u ∈ K ∧ u.val ∉ r.layer := by
    by_contra! no
    have sub : K.map r.simult.subtype ≤ r.layer := by
      rintro _ ⟨z,hz,rfl⟩
      exact no z hz
    have v := Submodule.finrank_mono sub
    rw [Submodule.finrank_map_subtype_eq,l,r.dim_real] at v
    have k := (restricted r b).finrank_range_add_finrank_ker
    have t := m b
    unfold K at v
    unfold rk at t
    omega
  obtain ⟨c,nc⟩ := not_forall.mp (mt ((in_layer r u.property).mpr) hc)
  exact ⟨_,n,fun d s hs => fixed_image (restricted r) m ⟨w,hw⟩ b n
    u hu c nc d ⟨s,hs⟩⟩

end Rank41.Extn

#print axioms Rank41.Extn.plane_of_lines
