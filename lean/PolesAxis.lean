import ExtnFaithful
import TwvPair
import MovingLimit

/-! # The two radial columns and their second powers -/

noncomputable section
namespace Rank41.Poles
open Module Matrix Rank41.Incidence Radial Motion Extn
variable {n : ℕ} {r : Radial n}


/-- The first readings normalized by the base diagonal. -/
def read (r : Radial n) : Mat4 →ₗ[ℂ] Words n :=
  LinearMap.pi fun i => (r.F.left i r.X)⁻¹ • r.F.left i

theorem read_at (M : Mat4) (i : Fin n) :
    read r M i = r.F.left i M / r.F.left i r.X := by
  change (r.F.left i r.X)⁻¹ • r.F.left i M = _
  rw [smul_eq_mul,mul_comm,div_eq_mul_inv]

theorem read_off (M : Mat4) {i : Fin n} (h : i ∈ r.I) : read r M i = 0 := by
  rw [read_at,r.silent _ h,div_zero]

theorem read_scale (M : Mat4) (w : Words n) : read r M * w = r.scale M w := by
  funext i
  rw [Pi.mul_apply,read_at,r.scale_apply]

def word (r : Radial n) : r.pairSpace →ₗ[ℂ] Words n :=
  (send r.F r.X).domRestrict r.pairSpace

theorem word_at (u : r.pairSpace) : word r u = send r.F r.X u.val := rfl

theorem word_ne {u : r.pairSpace} (nu : u ≠ 0) : word r u ≠ 0 :=
  fun e => nu (Subtype.ext (r.xinj (e.trans (map_zero _).symm)))

theorem read_X (B : Mat4) : read r r.X * send r.F r.X B = send r.F r.X B := by
  rw [read_scale,r.scale_x _ (fun _ h => h)]

theorem read_P (u : r.pairSpace) :
    read r r.P * word r u = send r.F r.X (r.mate u) := by
  rw [read_scale,word_at,r.scale_x _ (r.g.pure_respects r.pure),r.mate_eq]

theorem shift_independent {u : r.pairSpace} (nu : u ≠ 0) {a b : ℂ}
    (e : a • word r u + b • (read r r.P * word r u) = 0) :
    a = 0 ∧ b = 0 := by
  by_cases h : b = 0
  · rw [h,zero_smul,add_zero] at e
    exact ⟨(smul_eq_zero.mp e).resolve_right (word_ne nu),h⟩
  rw [read_P,r.mate_eq] at e
  exfalso
  apply no_scalar r.correct r.g.detects r.pure.independent _
    (show u.val ≠ 0 from fun z => nu (Subtype.ext z)) (b⁻¹ * -a)
  change send r.F r.P u.val = (b⁻¹ * -a) • word r u
  rw [← smul_smul,neg_smul,← eq_neg_of_add_eq_zero_right e,inv_smul_smul₀ h]

theorem no_recurrence {u : r.pairSpace} (nu : u ≠ 0) (a b : ℂ)
    (e : send r.F r.P (r.mate u) =
      a • send r.F r.X u.val + b • send r.F r.X (r.mate u)) : False := by
  let S := Submodule.span ℂ {u.val,r.mate u}
  have h : u.val ∈ S := Submodule.subset_span (by simp)
  have k : r.mate u ∈ S := Submodule.subset_span (by simp)
  have ne : S ≠ ⊥ := by
    intro z
    rw [z,Submodule.mem_bot] at h
    exact nu (Subtype.ext h)
  apply no_invariant r.correct r.g.toFrame.left_ne r.g.detects r.pure.independent
    (r.g.pure_respects r.pure) S ne
  intro B hb
  induction hb using Submodule.span_induction with
  | mem x m =>
    rcases m with rfl | hx
    · exact ⟨_,k,r.mate_eq u⟩
    obtain rfl := (Set.mem_singleton_iff.mp hx)
    exact ⟨_,S.add_mem (S.smul_mem a h) (S.smul_mem b k),by rw [map_add,map_smul,map_smul,e]⟩
  | zero => exact ⟨0,S.zero_mem,by rw [map_zero,map_zero]⟩
  | add x y _ _ i j =>
    obtain ⟨A,mA,eA⟩ := i
    obtain ⟨B,mB,eB⟩ := j
    exact ⟨_,S.add_mem mA mB,by rw [map_add,eA,eB,map_add]⟩
  | smul t x _ i =>
    obtain ⟨A,mA,eA⟩ := i
    exact ⟨_,S.smul_mem t mA,by rw [map_smul,eA,map_smul]⟩

theorem radial_independent {u : r.pairSpace} (nu : u ≠ 0) {a b c : ℂ}
    (e : a • ((read r r.X * read r r.X) * word r u) +
      b • ((read r r.X * read r r.P) * word r u) +
      c • ((read r r.P * read r r.P) * word r u) = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  rw [mul_assoc,mul_assoc,mul_assoc,read_P,word_at,read_X,read_X,read_X,
    read_scale,r.scale_x _ (r.g.pure_respects r.pure)] at e
  by_cases n : c = 0
  · rw [n,zero_smul,add_zero] at e
    have q := shift_independent nu (a := a) (b := b) (by rw [read_P,word_at]; exact e)
    exact ⟨q.1,q.2,n⟩
  exfalso
  apply no_recurrence nu (c⁻¹ * -a) (c⁻¹ * -b)
  rw [← smul_smul,← smul_smul,← smul_add,neg_smul,neg_smul,← neg_add,
    ← eq_neg_of_add_eq_zero_right e,inv_smul_smul₀ n]

end Rank41.Poles

#print axioms Rank41.Poles.no_recurrence
#print axioms Rank41.Poles.radial_independent

