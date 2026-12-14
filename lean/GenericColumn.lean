import PencilAvoid
import DualPair

/-! # A column avoiding the exceptional images of the pencil -/

noncomputable section
namespace Rank41.Pencil
open Module Matrix Rank41.Incidence

open CoefficientRankSum RectangularCompletion


open Filter Topology

variable {A N : LabelRead}

/-- Only one more hyperplane can be needed for the left kernel of A. -/
theorem auxiliary (p : Nice A N) :
    ∃ H : Submodule ℂ V, H ≠ ⊤ ∧ ∀ y, y ∉ H → ∀ x, (entries A).transpose *ᵥ x = 0 →
      N (vecMulVec x y) = 0 → (entries N).transpose *ᵥ x = 0 := by
  by_cases h : ∃ u, (entries A).transpose *ᵥ u = 0 ∧ (entries N).transpose *ᵥ u ≠ 0
  · obtain ⟨u,ha,hn⟩ := h
    have nu : u ≠ 0 := by rintro rfl; exact hn (mulVec_zero _)
    refine ⟨LinearMap.ker (evalRow N u),?_,?_⟩
    · obtain ⟨v,hv⟩ := normalized_dot hn
      intro eq
      have hz : v ∈ LinearMap.ker (evalRow N u) := by rw [eq]; exact Submodule.mem_top
      change N (vecMulVec u v) = 0 at hz
      rw [read_outer',hv] at hz
      exact one_ne_zero hz
    intro y ny x hx z
    let K := LinearMap.ker (entries A).transpose.mulVecLin
    have eq : Submodule.span ℂ {u} = K := by
      apply Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr ha)
      rw [finrank_span_singleton nu]
      have t := ker_dim (entries A).transpose
      rw [Matrix.rank_transpose] at t
      have r := p.high
      unfold K
      omega
    have q : x ∈ Submodule.span ℂ {u} := by rw [eq]; exact hx
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp q
    have gn : N (vecMulVec u y) ≠ 0 := ny
    rw [smul_vecMulVec,map_smul,smul_eq_mul] at z
    rw [(mul_eq_zero.mp z).resolve_right gn,zero_smul,mulVec_zero]
  · push Not at h
    exact ⟨⊥,bot_ne_top,fun _ _ x hx _ => h x hx⟩

structure Generic (A N : LabelRead) (y : V) : Prop where
  col : Full (evalCol A y) (evalCol N y)
  away : ∀ c : ℂ, (entries N - c • entries A).rank ≤ 2 →
    entries A *ᵥ y ∉ cols (entries N - c • entries A)
  kernel : ∀ x, (entries A).transpose *ᵥ x = 0 → N (vecMulVec x y) = 0 →
    (entries N).transpose *ᵥ x = 0

theorem full_along {y : V} (h : Full (evalCol A y) (evalCol N y)) (v : V) :
    ∀ᶠ t in 𝓝 (0 : ℂ), Full (evalCol A (step y v t)) (evalCol N (step y v t)) := by
  apply Full.along (F := fun t => evalCol A (step y v t)) (G := fun t => evalCol N (step y v t))
  · simpa only [step_zero] using h
  · exact fun _ => cont_outer _ continuous_const (cont_step _ _)
  · exact fun _ => cont_outer _ continuous_const (cont_step _ _)

theorem generic (p : Nice A N) : ∃ y, Generic A N y := by
  obtain ⟨G,ng,k⟩ := auxiliary p
  let E := {c : ℂ | (entries N - c • entries A).rank ≤ 2}
  let _ : Finite E := (finite_low p.high (entries N)).to_subtype
  let H : Option E → Submodule ℂ V
    | none => G
    | some c => (cols (entries N - c.val • entries A)).comap (entries A).mulVecLin
  have ne (i) : H i ≠ ⊤ := by
    cases i with
    | none => exact ng
    | some c =>
      intro eq
      have sub : cols (entries A) ≤ cols (entries N - c.val • entries A) := by
        rintro _ ⟨v,rfl⟩
        have m : v ∈ H (some c) := by rw [eq]; exact Submodule.mem_top
        exact m
      have lt : (entries N - c.val • entries A).rank < (entries A).rank :=
        Nat.lt_of_le_of_lt c.property p.high
      exact Nat.not_le_of_lt lt (Submodule.finrank_mono sub)
  obtain ⟨w,d,e,r⟩ := independent_high (entries A).mulVecLin (entries N).mulVecLin
    ((show 2 ≤ 3 by decide).trans p.high) p.non_scalar
  have t : Full (evalCol A w) (evalCol N w) := ⟨d,e,col_tests r⟩
  obtain ⟨y,h,avoid⟩ := avoid_family H ne (P := fun z => Full (evalCol A z) (evalCol N z)) w
    (full_along t)
  exact ⟨y,h,fun c hc => avoid (some ⟨c,hc⟩),k y (avoid none)⟩

end Rank41.Pencil

#print axioms Rank41.Pencil.generic
