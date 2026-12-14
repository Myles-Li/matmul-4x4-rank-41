import VaryRank

/-! # Polynomial curves with a marked leading coefficient

Horner expansion keeps vector polynomials independent of any choice of coordinates.
The coefficient at the indicated degree also records the value at infinity on
the parameter line.
-/

noncomputable section
namespace Rank41.Extn
open Module Filter

variable {X Y Z : Type} [AddCommGroup X] [Module ℂ X]
    [AddCommGroup Y] [Module ℂ Y] [AddCommGroup Z] [Module ℂ Z]

inductive Runs : (ℂ → X) → ℕ → X → Prop
  | const (x : X) : Runs (fun _ => x) 0 x
  | succ (a : X) {f : ℂ → X} {n : ℕ} {v : X} (h : Runs f n v) :
      Runs (fun t => a + t • f t) (n+1) v

def Curve (f : ℂ → X) : Prop := ∃ n v, Runs f n v

namespace Runs

variable {f g : ℂ → X} {v w : X} {n m : ℕ}

theorem curve (h : Runs f n v) : Curve f := ⟨_,_,h⟩

theorem map (h : Runs f n v) (L : X →ₗ[ℂ] Y) : Runs (fun t => L (f t)) n (L v) := by
  induction h with
  | const x => exact .const _
  | succ x h ih => simp only [map_add,map_smul]; exact .succ _ ih

theorem add (hf : Runs f n v) (hg : Runs g n w) :
    Runs (fun t => f t + g t) n (v + w) := by
  induction hf generalizing g w with
  | const x => cases hg; exact .const _
  | succ x h ih =>
    cases hg with
    | succ y k =>
      simp only [add_add_add_comm x _ y,← smul_add]
      exact .succ _ (ih k)

theorem zero (n : ℕ) : Runs (fun _ => (0 : X)) n 0 := by
  induction n with
  | zero => exact .const _
  | succ _ ih => simpa using Runs.succ 0 ih

theorem bump (h : Runs f n v) : Runs f (n+1) 0 := by
  induction h with
  | const x => simpa using Runs.succ x (Runs.const (0 : X))
  | succ x h ih => exact .succ _ ih

theorem pad (h : Runs f n v) (p : n < m) : Runs f m 0 := by
  induction m, p using Nat.le_induction with
  | base => exact h.bump
  | succ _ _ ih => exact ih.bump

theorem lower (h : Runs f (n+1) 0) : ∃ w, Runs f n w := by
  induction n generalizing f with
  | zero =>
    cases h with
    | succ a k =>
      cases k
      exact ⟨a, by simpa using Runs.const a⟩
  | succ n ih =>
    cases h with
    | succ a k =>
      obtain ⟨w,l⟩ := ih k
      exact ⟨w,.succ a l⟩

theorem at_zero (h : Runs f 0 v) : ∀ t, f t = v := by cases h; intro; rfl

theorem bilinear (L : X →ₗ[ℂ] Y →ₗ[ℂ] Z) (h : Runs f n v) {g : ℂ → Y} {w : Y}
    (k : Runs g m w) : Runs (fun t => L (f t) (g t)) (n+m) (L v w) := by
  induction h with
  | const a => rw [zero_add]; exact k.map _
  | @succ a f n v h ih =>
    have p := ((k.map (L a)).pad (show m < n+m+1 by omega)).add (Runs.succ 0 ih)
    rw [zero_add] at p
    rw [show n+1+m=n+m+1 by omega]
    simpa only [zero_add,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply] using p

theorem smul {c : ℂ → ℂ} {a : ℂ} (p : Runs c m a) (h : Runs f n v) :
    Runs (fun t => c t • f t) (m+n) (a • v) :=
  bilinear ((LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight (LinearMap.id : X →ₗ[ℂ] X)) p h

theorem diff (h : Runs f (n+1) v) (a : ℂ) :
    ∃ g, Runs g n v ∧ ∀ t, f t - f a = (t-a) • g t := by
  induction n generalizing f with
  | zero =>
    cases h with
    | succ b k =>
      cases k
      exact ⟨_,.const v,fun t => by rw [add_sub_add_left_eq_sub,sub_smul]⟩
  | succ n ih =>
    cases h with
    | @succ b w _ _ k =>
      obtain ⟨g,q,r⟩ := ih k
      have p := k.add ((q.map (a • (LinearMap.id : X →ₗ[ℂ] X))).bump)
      rw [add_zero] at p
      refine ⟨_,p,?_⟩
      intro t
      change _ = (t-a) • (w t + a • g t)
      rw [add_sub_add_left_eq_sub,smul_add,smul_comm _ a,← r,sub_smul,smul_sub]
      abel

theorem scalar {f : ℂ → ℂ} {a : ℂ} (p : Runs f n a) (ha : a ≠ 0) :
    ∃ P : Polynomial ℂ, P ≠ 0 ∧ P.natDegree = n ∧ ∀ t, P.eval t = f t := by
  induction p with
  | const a => exact ⟨Polynomial.C a,by simpa,Polynomial.natDegree_C _,by simp⟩
  | @succ x f n a h ih =>
    obtain ⟨P,hP,d,e⟩ := ih ha
    have eq : (Polynomial.C x + Polynomial.X * P).natDegree = n+1 := by
      rw [Polynomial.natDegree_C_add,Polynomial.natDegree_X_mul hP,d]
    refine ⟨_,fun h => ?_,eq,fun t => ?_⟩
    · rw [h,Polynomial.natDegree_zero] at eq
      omega
    · simp [e]

theorem vanishing (h : Runs f n v) (e : ∀ᶠ t in cofinite, f t = 0) : v = 0 := by
  by_contra nv
  obtain ⟨l,nl,_⟩ := Submodule.exists_le_ker_of_notMem (v := v) (p := (⊥ : Submodule ℂ X)) nv
  obtain ⟨P,nP,_,hp⟩ := (h.map l).scalar nl
  have t : ∀ᶠ x in cofinite, ¬ P.IsRoot x :=
    eventually_cofinite.mpr (by simpa only [not_not] using Polynomial.finite_setOfPred_isRoot nP)
  obtain ⟨x,hx,k⟩ := (t.and e).exists
  exact hx (by rw [Polynomial.IsRoot,hp,k,map_zero])

theorem vanishing_all (h : Runs f n v) (e : ∀ᶠ t in cofinite, f t = 0) :
    ∀ t, f t = 0 := by
  induction n generalizing v with
  | zero => rw [h.vanishing e] at h; exact h.at_zero
  | succ _ ih =>
    rw [h.vanishing e] at h
    obtain ⟨w,g⟩ := h.lower
    exact ih g

theorem root (h : Runs f n v) (d : n ≠ 0)
    (l : X →ₗ[ℂ] ℂ) (nl : l v ≠ 0) : ∃ t, l (f t) = 0 := by
  obtain ⟨P,_,hp,a⟩ := (h.map l).scalar nl
  obtain ⟨t,q⟩ := IsAlgClosed.exists_root P (by
    intro z
    apply d
    rw [← hp,Polynomial.natDegree,z]
    rfl)
  exact ⟨t,(a t).symm.trans q⟩

end Runs

end Rank41.Extn

#print axioms Rank41.Extn.Runs.bilinear
#print axioms Rank41.Extn.Runs.vanishing
#print axioms Rank41.Extn.Runs.root
