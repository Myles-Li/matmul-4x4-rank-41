import ExtnSection

/-! # Vector polynomials of bounded degree -/

noncomputable section
namespace Rank41.Poles
open Module Motion Extn


open Filter

variable {X Y : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]

def bounded (X : Type) [AddCommGroup X] [Module ℂ X] (d : ℕ) : Submodule ℂ (ℂ → X) where
  carrier := {u | ∃ x, Runs u d x}
  zero_mem' := ⟨_,Runs.zero d⟩
  add_mem' := by
    rintro _ _ ⟨_,p⟩ ⟨_,q⟩
    exact ⟨_,p.add q⟩
  smul_mem' := by
    rintro c _ ⟨_,p⟩
    exact ⟨_,p.map (c • LinearMap.id)⟩

def flat (X : Type) [AddCommGroup X] [Module ℂ X] : X →ₗ[ℂ] bounded X 0 where
  toFun x := ⟨fun _ => x,_,Runs.const x⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem flat_ok : Function.Bijective (flat X) := by
  refine ⟨fun x y e => congrFun (congrArg Subtype.val e) 0,?_⟩
  rintro ⟨f,v,p⟩
  exact ⟨v,Subtype.ext (funext fun t => (p.at_zero t).symm)⟩

def horner (X : Type) [AddCommGroup X] [Module ℂ X] (d : ℕ) :
    X × bounded X d →ₗ[ℂ] bounded X (d+1) where
  toFun p := ⟨fun t => p.1 + t • p.2.val t,by
    obtain ⟨_,e⟩ := p.2.property
    exact ⟨_,Runs.succ _ e⟩⟩
  map_add' p q := Subtype.ext (funext fun t => by
    change p.1+q.1 + t • (p.2.val t + q.2.val t) =
      p.1 + t • p.2.val t + (q.1 + t • q.2.val t)
    rw [smul_add,add_add_add_comm p.1 q.1])
  map_smul' c p := Subtype.ext (funext fun t => by
    change c • p.1 + t • c • p.2.val t = c • (p.1 + t • p.2.val t)
    rw [smul_add,smul_comm c t])

theorem horner_ok (d : ℕ) : Function.Bijective (horner X d) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨x,⟨f,v,p⟩⟩ h
    have a (t : ℂ) : x + t • f t = 0 := congrFun (congrArg Subtype.val h) t
    have k : x = 0 := by simpa using a 0
    subst x
    have z : ∀ᶠ t : ℂ in cofinite, f t = 0 := by
      filter_upwards [eventually_cofinite_ne 0] with t nt
      exact (smul_eq_zero.mp (by simpa using a t : t • f t = 0)).resolve_left nt
    exact Prod.ext rfl (Subtype.ext (funext (p.vanishing_all z)))
  rintro ⟨f,v,p⟩
  cases p with
  | succ x g => exact ⟨(x,⟨_,_,g⟩),rfl⟩

theorem degree_size [FiniteDimensional ℂ X] (d : ℕ) :
    FiniteDimensional ℂ (bounded X d) ∧ finrank ℂ (bounded X d) = (d+1) * finrank ℂ X := by
  induction d with
  | zero =>
    let e := LinearEquiv.ofBijective (flat X) flat_ok
    exact ⟨Module.Finite.equiv e,by rw [← e.finrank_eq]; simp⟩
  | succ d ih =>
    let e := LinearEquiv.ofBijective (horner X d) (horner_ok d)
    have := ih.1
    refine ⟨Module.Finite.equiv e,?_⟩
    rw [← e.finrank_eq,finrank_prod,ih.2]
    ring

instance [FiniteDimensional ℂ X] (d : ℕ) : FiniteDimensional ℂ (bounded X d) :=
  (degree_size d).1

end Rank41.Poles

#print axioms Rank41.Poles.degree_size

