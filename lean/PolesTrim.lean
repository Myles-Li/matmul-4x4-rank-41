import PolesHorner

/-! # A bounded section of a rectangular matrix pencil -/

noncomputable section
namespace Rank41.Poles
open Module Motion Extn Filter


variable {X Y : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]

def constantPart (d : ℕ) : (X →ₗ[ℂ] Y) →ₗ[ℂ] bounded X d →ₗ[ℂ] bounded Y (d+1) where
  toFun A := {
    toFun := fun x => ⟨fun t => A (x.val t),by
      obtain ⟨u,h⟩ := x.property
      exact ⟨_,(h.map A).bump⟩⟩
    map_add' := fun x y => Subtype.ext (funext fun t => A.map_add _ _)
    map_smul' := fun c x => Subtype.ext (funext fun t => A.map_smul _ _)
  }
  map_add' _ _ := LinearMap.ext fun _ => rfl
  map_smul' _ _ := LinearMap.ext fun _ => rfl

def rising (d : ℕ) (B : X →ₗ[ℂ] Y) : bounded X d →ₗ[ℂ] bounded Y (d+1) where
  toFun x := ⟨fun t => t • B (x.val t),by
    obtain ⟨u,h⟩ := x.property
    exact ⟨_,by simpa only [zero_add] using Runs.succ 0 (h.map B)⟩⟩
  map_add' x y := Subtype.ext (funext fun t => by
    change t • B (x.val t + y.val t) = t • B (x.val t) + t • B (y.val t)
    rw [map_add,smul_add])
  map_smul' c x := Subtype.ext (funext fun t => by
    change t • B (c • x.val t) = c • t • B (x.val t)
    rw [map_smul,smul_comm c t])

abbrev pencil (d : ℕ) (A B : X →ₗ[ℂ] Y) := constantPart d A + rising d B

theorem pencil_value (d : ℕ) (A B : X →ₗ[ℂ] Y) (x : bounded X d) (t : ℂ) :
    (pencil d A B x).val t = (A + t • B) (x.val t) := rfl

theorem free_polynomial [FiniteDimensional ℂ X] [FiniteDimensional ℂ Y]
    (A B : X →ₗ[ℂ] Y) (h : finrank ℂ Y < finrank ℂ X) :
    ∃ u : bounded X (finrank ℂ Y), u ≠ 0 ∧ pencil _ A B u = 0 := by
  let d := finrank ℂ Y
  have small : finrank ℂ (bounded Y (d+1)) < finrank ℂ (bounded X d) := by
    rw [(degree_size (X := Y) _).2,(degree_size (X := X) _).2]
    unfold d
    nlinarith
  obtain ⟨u,m,n⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := pencil d A B) small)
  exact ⟨u,n,m⟩

theorem trim {P : ℂ → X → Prop} {d : ℕ} {u : ℂ → X} {v : X}
    (m : Runs u d v) (n : u ≠ 0) (s : ∀ᶠ t in cofinite, P t (u t))
    (hom : ∀ t x c, c ≠ (0 : ℂ) → P t (c • x) → P t x) :
    ∃ (f : ℂ → X) (e : ℕ) (w : X), e ≤ d ∧ Runs f e w ∧ w ≠ 0 ∧
      (∀ t, f t ≠ 0) ∧ ∀ᶠ t in cofinite, P t (f t) := by
  induction d generalizing u v with
  | zero =>
    have a : v ≠ 0 := fun h => n (funext fun t => (m.at_zero t).trans h)
    exact ⟨_,_,_,le_rfl,m,a,fun t => (m.at_zero t).symm ▸ a,s⟩
  | succ d ih =>
    have reduce {f : ℂ → X} {w : X} (k : Runs f d w) (nf : f ≠ 0)
        (g : ∀ᶠ t in cofinite, P t (f t)) :
        ∃ (f : ℂ → X) (e : ℕ) (w : X), e ≤ d+1 ∧ Runs f e w ∧ w ≠ 0 ∧
          (∀ t, f t ≠ 0) ∧ ∀ᶠ t in cofinite, P t (f t) := by
      obtain ⟨v,j,z,h,r⟩ := ih k nf g
      exact ⟨v,j,z,Nat.le_succ_of_le h,r⟩
    by_cases a : v = 0
    · subst v
      obtain ⟨w,r⟩ := m.lower
      exact reduce r n s
    by_cases k : ∀ t, u t ≠ 0
    · exact ⟨_,_,_,le_rfl,m,a,k,s⟩
    push Not at k
    obtain ⟨t,kt⟩ := k
    obtain ⟨f,hf,ef⟩ := m.diff t
    have eq (x) : u x = (x-t) • f x := by simpa [kt] using ef x
    apply reduce hf
    · intro z
      apply n
      funext x
      simp [eq,z]
    filter_upwards [s,eventually_cofinite_ne t] with x hx nx
    exact hom _ _ _ (sub_ne_zero.mpr nx) (by rwa [← eq])

end Rank41.Poles

#print axioms Rank41.Poles.free_polynomial
#print axioms Rank41.Poles.trim

