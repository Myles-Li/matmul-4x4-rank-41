import SlcChain

/-! # Scalar factors of linear and quadratic vector maps -/

noncomputable section
namespace Rank41.Slc
open Module Matrix Rank41.Incidence Motion Extn Filter

variable {X Y : Type} [AddCommGroup X] [Module ℂ X]
    [AddCommGroup Y] [Module ℂ Y]

def DenseTest (P : X → Prop) := ∀ c : X, ∃ d, ∀ᶠ t : ℂ in cofinite, P (c + t • d)

theorem DenseTest.holds {P : X → Prop} (h : DenseTest P)
    (g : X → Y) (p : ∀ c d, Curve (fun t => g (c + t • d))) (k : ∀ x, P x → g x = 0) :
    ∀ x, g x = 0 := by
  intro x
  obtain ⟨d,hd⟩ := h x
  simpa using (p x d).vanishing_all (hd.mono fun _ ht => k _ ht) 0

theorem DenseTest.linear {P : X → Prop} (h : DenseTest P)
    (g : X →ₗ[ℂ] Y) (k : ∀ x, P x → g x = 0) : ∀ x, g x = 0 :=
  h.holds g (fun c d => (Curve.line c d).map g) k

theorem test_normalize {v : Y} (nv : v ≠ 0) : ∃ f : Y →ₗ[ℂ] ℂ, f v = 1 := by
  obtain ⟨f,nf⟩ := separate nv
  exact ⟨(f v)⁻¹ • f,inv_mul_cancel₀ nf⟩

theorem same_line {x z : X →ₗ[ℂ] Y} [FiniteDimensional ℂ X] (d : 2 ≤ rk x)
    (h : ∀ c, x c ≠ 0 → z c ∈ line (x c)) :
    ∃ a : ℂ, ∀ c, z c = a • x c := by
  obtain ⟨u,nu⟩ : ∃ u, x u ≠ 0 := by
    by_contra! k
    have e : x = 0 := LinearMap.ext k
    rw [e,rk,LinearMap.range_zero,finrank_bot] at d
    contradiction
  obtain ⟨a,ea⟩ := Submodule.mem_span_singleton.mp (h _ nu)
  have H : DenseTest (fun c => x c ∉ line (x u)) := by
    obtain ⟨v,hv⟩ : ∃ v, x v ∉ line (x u) := by
      by_contra! k
      have i : LinearMap.range x ≤ line (x u) := by rintro _ ⟨w,rfl⟩; exact k w
      exact Nat.not_le_of_lt d ((Submodule.finrank_mono i).trans (line_le _))
    intro c
    have g : Curve (fun t : ℂ => (line (x u)).mkQ (x (c + t • v))) :=
      ((Curve.line c v).map x).map _
    have nz : ∃ b : ℂ, (line (x u)).mkQ (x (c + b • v)) ≠ 0 := by
      by_contra! bad
      have f := bad 0
      simp only [zero_smul,add_zero] at f
      have e := bad 1
      rw [one_smul,map_add,map_add,f,zero_add] at e
      exact hv ((Submodule.Quotient.mk_eq_zero _).mp e)
    obtain ⟨b,hb⟩ := nz
    exact ⟨v,(g.generic_ne (a := b) hb).mono fun _ t m =>
      t ((Submodule.Quotient.mk_eq_zero _).mpr m)⟩
  refine ⟨a,fun c => sub_eq_zero.mp (H.linear (z - a • x) ?_ c)⟩
  intro v hv
  have nv : x v ≠ 0 := fun e => hv (e.symm ▸ Submodule.zero_mem _)
  have n : x (v + u) ≠ 0 := by
    intro e
    rw [map_add] at e
    exact hv (Submodule.mem_span_singleton.mpr ⟨-1,by rw [neg_one_smul,
      eq_neg_of_add_eq_zero_left e]⟩)
  obtain ⟨b,eb⟩ := Submodule.mem_span_singleton.mp (h v nv)
  obtain ⟨p,ep⟩ := Submodule.mem_span_singleton.mp (h _ n)
  rw [map_add,map_add,← eb,← ea,smul_add] at ep
  have eq : (p-b) • x v = (a-p) • x u := by
    rw [sub_smul,sub_smul,sub_eq_sub_iff_add_eq_add,add_comm (a • _)]
    exact ep
  have pb : p = b := by
    by_contra ne
    exact hv (((line (x u)).smul_mem_iff (sub_ne_zero.mpr ne)).mp
      (Submodule.mem_span_singleton.mpr ⟨_,eq.symm⟩))
  rw [pb,sub_self,zero_smul,eq_comm,smul_eq_zero] at eq
  rw [LinearMap.sub_apply,LinearMap.smul_apply,sub_eq_zero,sub_eq_zero.mp (eq.resolve_right nu),eb]

theorem quadratic_factor (x : X →ₗ[ℂ] Y) (A : X →ₗ[ℂ] Y →ₗ[ℂ] Y)
    (h : ∀ c, A c (x c) ∈ line (x c)) {v : X} (nv : x v ≠ 0) :
    ∃ l : X →ₗ[ℂ] ℂ, ∀ c, A c (x c) = l c • x c := by
  obtain ⟨f,hf⟩ := test_normalize nv
  let k := f.comp x
  let l : X →ₗ[ℂ] ℂ := f.comp ((A v).comp x + A.flip (x v)) - f (A v (x v)) • k
  have n (c) (e : f (x c) = 0) : f (A c (x c)) = 0 := by
    obtain ⟨a,q⟩ := Submodule.mem_span_singleton.mp (h c)
    rw [← q,map_smul,e,smul_zero]
  have eq (c : X) : f (A c (x c)) = f (x c) * l c := by
    have a := n (c - f (x c) • v) (by rw [map_sub,map_smul,map_sub,map_smul,hf,smul_eq_mul,
      mul_one,sub_self])
    simp only [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul] at a
    simp only [l,k,LinearMap.comp_apply,LinearMap.sub_apply,LinearMap.smul_apply,
      LinearMap.add_apply,LinearMap.flip_apply,map_add,smul_eq_mul]
    linear_combination a
  have H : DenseTest (fun c => f (x c) ≠ 0) := by
    intro c
    refine ⟨v,?_⟩
    filter_upwards [eventually_cofinite_ne (-f (x c))] with t ht
    rw [map_add,map_add,map_smul,map_smul,hf,smul_eq_mul,mul_one]
    exact fun e => ht (eq_neg_of_add_eq_zero_right e)
  refine ⟨l,fun c => sub_eq_zero.mp (H.holds (fun w => A w (x w) - l w • x w)
    (fun b d => ((Curve.line b d).bilinear A ((Curve.line b d).map x)).sub
      (((Curve.line b d).map l).smul ((Curve.line b d).map x))) ?_ c)⟩
  intro w hw
  obtain ⟨s,hs⟩ := Submodule.mem_span_singleton.mp (h w)
  have p := eq w
  rw [← hs,map_smul,smul_eq_mul,mul_comm] at p
  rw [← hs,mul_left_cancel₀ hw p,sub_self]

end Rank41.Slc

#print axioms Rank41.Slc.quadratic_factor
#print axioms Rank41.Slc.same_line
