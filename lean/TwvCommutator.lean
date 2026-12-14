import TwvTraceWords

/-! # Two endomorphisms without a common eigenline -/

noncomputable section
namespace Rank41.Twv
open Module Matrix Rank41.Incidence
variable {X : Type} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]


def Eigenline (A B : End ℂ X) : Prop :=
  ∃ x : X, x ≠ 0 ∧ ∃ a b : ℂ, A x = a • x ∧ B x = b • x

theorem eigenline_of_commute [Nontrivial X] {A B : End ℂ X}
    (h : ∀ x, A (B x) = B (A x)) : Eigenline A B := by
  obtain ⟨a,ha⟩ := A.exists_eigenvalue
  let E := A.eigenspace a
  have hz : Nontrivial E := Submodule.nontrivial_iff_ne_bot.mpr ha
  have stable : ∀ x ∈ E, B x ∈ E := by
    intro x hx
    apply End.mem_eigenspace_iff.mpr
    rw [h,End.mem_eigenspace_iff.mp hx,map_smul]
  obtain ⟨b,hb⟩ := End.exists_eigenvalue (B.restrict stable)
  obtain ⟨x,hx⟩ := hb.exists_hasEigenvector
  exact ⟨x.val,fun e => hx.2 (Subtype.ext e),a,b,End.mem_eigenspace_iff.mp x.property,
    congrArg Subtype.val hx.apply_eq_smul⟩

theorem eigenline_of_factored {A B : End ℂ X} {ℓ : X →ₗ[ℂ] ℂ} {z : X}
    (nz : z ≠ 0) (e : A * B - B * A = ℓ.smulRight z) : Eigenline A B := by
  let W : Submodule ℂ X := {
    carrier := {x | ∀ i j : ℕ, ℓ ((A ^ i) ((B ^ j) x)) = 0}
    zero_mem' := by simp
    add_mem' := fun a b i j => by simp [a i j,b i j]
    smul_mem' := fun c _ a i j => by simp [a i j] }
  have stableB : ∀ x ∈ W, B x ∈ W := by
    intro x hx i j
    rw [← End.mul_apply (B ^ j) B,← pow_succ]
    exact hx i _
  have shuffle (x : X) (hx : x ∈ W) : A (B x) = B (A x) := by
    have h := LinearMap.congr_fun e x
    have k : ℓ x = 0 := by simpa using hx 0 0
    rw [LinearMap.sub_apply,LinearMap.smulRight_apply,k,zero_smul] at h
    exact sub_eq_zero.mp h
  have stableA : ∀ x ∈ W, A x ∈ W := by
    intro x hx i j
    have move : (B ^ j) (A x) = A ((B ^ j) x) := by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [pow_succ',End.mul_apply,End.mul_apply,ih]
        apply (shuffle _ _).symm
        intro a b
        rw [← End.mul_apply (B ^ b) (B ^ j),← pow_add]
        exact hx _ _
    rw [move,← End.mul_apply,← pow_succ]
    exact hx _ _
  have hw : z ∈ W := trace_vanish e
  have ne : Nontrivial W := ⟨⟨⟨z,hw⟩,0,fun h => nz (congrArg Subtype.val h)⟩⟩
  have h (x : W) : (A.restrict stableA) ((B.restrict stableB) x) =
      (B.restrict stableB) ((A.restrict stableA) x) := Subtype.ext (shuffle _ x.property)
  obtain ⟨x,nx,a,b,u,v⟩ := eigenline_of_commute h
  exact ⟨x.val,fun f => nx (Subtype.ext f),a,b,congrArg Subtype.val u,congrArg Subtype.val v⟩

theorem comm_rank [Nontrivial X] {A B : End ℂ X} (ne : ¬ Eigenline A B) :
    2 ≤ rk (A * B - B * A) := by
  by_contra! low
  let C := A * B - B * A
  by_cases h : LinearMap.range C = ⊥
  · apply ne
    apply eigenline_of_commute
    intro x
    exact sub_eq_zero.mp (show C x = 0 by
      have h' : C x ∈ LinearMap.range C := ⟨x,rfl⟩
      rwa [h,Submodule.mem_bot] at h')
  obtain ⟨z,hz,nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  have eq : Submodule.span ℂ {z} = LinearMap.range C :=
    Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hz)
      (by rw [finrank_span_singleton nz]; exact Nat.le_of_lt_succ low)
  obtain ⟨f,hf,_⟩ := Submodule.exists_le_ker_of_notMem
    (show z ∉ (⊥ : Submodule ℂ X) from nz)
  apply ne
  apply eigenline_of_factored (ℓ := (f z)⁻¹ • f.comp C) nz
  apply LinearMap.ext
  intro x
  obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp
    (show C x ∈ Submodule.span ℂ {z} from eq.symm ▸
      (show C x ∈ LinearMap.range C from ⟨x,rfl⟩))
  change C x = ((f z)⁻¹ * f (C x)) • z
  rw [← ha,map_smul,smul_eq_mul,mul_comm a,inv_mul_cancel_left₀ hf]

end Rank41.Twv

#print axioms Rank41.Twv.comm_rank
