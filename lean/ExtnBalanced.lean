import ExtnSingle

/-! # A symmetric response with one extra coefficient -/

noncomputable section
namespace Rank41.Extn
open Module Matrix Rank41.Incidence Radial Motion Pencil Filter
variable {n : ℕ} (r : Radial n)

abbrev Form := T →ₗ[ℂ] ℂ

def Balanced (L : Operator) (H : T →ₗ[ℂ] V) (l : Form) :=
  ∀ x y : T, vecMulVec x.1 (H y) + l y • L x.1 = vecMulVec y.1 (H x) + l x • L y.1

variable {L : Operator} {H : T →ₗ[ℂ] V} {l : Form}

theorem Balanced.kernel (b : Balanced L H l) {x : T} (hx : l x = 0) : H x = 0 := by
  by_contra nz
  have small : finrank ℂ (LinearMap.ker l) ≤ 3 := by
    apply small_tail _ (a := x.1)
    intro t ht
    have e := b t x
    rw [hx,show l t = 0 from ht,zero_smul,zero_smul,add_zero,add_zero] at e
    exact column_ray e nz
  have a := l.finrank_range_add_finrank_ker
  have c := Submodule.finrank_le (LinearMap.range l)
  rw [finrank_self] at c
  rw [dimT] at a
  omega

theorem Balanced.zero (b : Balanced L H l) (red : Reduced L) : H = 0 := by
  by_cases h : ∀ x, l x = 0
  · exact LinearMap.ext fun x => b.kernel (h x)
  push Not at h
  obtain ⟨v,hv⟩ := h
  let u := (l v)⁻¹ • v
  have lu : l u = 1 := by rw [map_smul,smul_eq_mul,inv_mul_cancel₀ hv]
  have e (x) : H x = l x • H u := by
    have a := b.kernel (x := x-l x • u)
      (by rw [map_sub,map_smul,lu,smul_eq_mul,mul_one,sub_self])
    rwa [map_sub,map_smul,sub_eq_zero] at a
  let r := LinearMap.inl ℂ V (ℂ × ℂ)
  have z : H u = 0 := by
    apply red _ (l.comp r) (vecMulVec u.1 (H u) + L u.1)
    intro a
    have q := b (r a) u
    rw [lu,one_smul,add_comm,e (r a),vecMulVec_smul,← smul_add] at q
    exact q
  exact LinearMap.ext fun x => (e x).trans (by rw [z,smul_zero]; rfl)

def Tied (L : Operator) (l : Form) := ∀ x y : T, l y • L x.1 = l x • L y.1

theorem Balanced.tied (b : Balanced L H l) (red : Reduced L) : Tied L l := by
  intro x y
  have h := b x y
  rwa [b.zero red,LinearMap.zero_apply,LinearMap.zero_apply,vecMulVec_zero,vecMulVec_zero,
    zero_add,zero_add] at h

theorem Tied.outer (t : Tied L l) (n : l ≠ 0) :
    ∃ C : Mat4, ∀ x : T, L x.1 = l x • C := by
  obtain ⟨u,nu⟩ : ∃ u, l u ≠ 0 := by by_contra! q; exact n (LinearMap.ext q)
  refine ⟨(l u)⁻¹ • L u.1,fun x => ?_⟩
  rw [smul_comm,← t,inv_smul_smul₀ nu]

theorem Tied.compare (t : Tied L l) {C : Mat4} (n : C ≠ 0)
    {a : V} (e : ∀ x : T, L x.1 = (x.1 ⬝ᵥ a) • C) (x y : T) :
    l y * (x.1 ⬝ᵥ a) = l x * (y.1 ⬝ᵥ a) := by
  apply sub_eq_zero.mp
  have h := t x y
  rw [e,e,smul_smul,smul_smul,← sub_eq_zero,← sub_smul] at h
  exact (smul_eq_zero.mp h).resolve_right n

variable {r} {b : V} {B : r.pairSpace}

namespace Single

theorem balanced (s : Single r) (g : r.Covered) (m : B ∈ r.onPlane b) :
    Balanced s.T₀ ((s.σ b).comp (r.shot b B)) ((s.β b).comp (r.shot b B)) := by
  intro x y
  have k (x) : r.shot b B x ∈ r.simult := r.shot_simult g m ⟨_,rfl⟩
  have a (x y) : r.decode (r.panel b x) (r.shot b B y) =
      vecMulVec x.1 (s.σ b (r.shot b B y)) + s.β b (r.shot b B y) • s.T₀ x.1 := by
    rw [r.read_panel (k y),s.read _ _ _ (k y)]
  simp only [LinearMap.comp_apply]
  rw [← a,← a,shot_apply,shot_apply,decode_exchange]

theorem no_row (s : Single r) (g : r.Covered) (m : B ∈ r.onPlane b) (x : T) :
    s.σ b (r.shot b B x) = 0 :=
  LinearMap.congr_fun ((s.balanced g m).zero s.red) x

theorem tied (s : Single r) (g : r.Covered) (m : B ∈ r.onPlane b) :
    Tied s.T₀ ((s.β b).comp (r.shot b B)) := (s.balanced g m).tied s.red

theorem square (s : Single r) (g : r.Covered) (m : B ∈ r.onPlane b) (x y : T) :
    r.decode (r.panel b x) (r.shot b B y) = s.β b (r.shot b B y) • s.T₀ x.1 := by
  have k : r.shot b B y ∈ r.simult := r.shot_simult g m ⟨_,rfl⟩
  rw [r.read_panel k,s.read _ _ _ k,s.no_row g m,vecMulVec_zero,zero_add]

end Single
end Rank41.Extn

#print axioms Rank41.Extn.Single.square
