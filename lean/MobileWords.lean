import SimultKernel
import PeakRank

/-! # A first-order lift on the same label support -/

noncomputable section
namespace Rank41.Radial
open Module Matrix Rank41.Incidence
variable {n : ℕ} (r : Radial n)

open Motion


def supported (s : Set (Fin n)) : Submodule ℂ r.pairSpace where
  carrier := {B | ∀ i ∈ s, r.F.right i B.val = 0}
  zero_mem' := by simp
  add_mem' := fun ha hb i hi => by simp [ha i hi,hb i hi]
  smul_mem' := fun c _ h i hi => by simp [h i hi]

abbrev wordQuot := Words n ⧸ r.realWords

def trial (b : V) : r.pairSpace →ₗ[ℂ] V →ₗ[ℂ] r.wordQuot where
  toFun B := r.realWords.mkQ.comp ((pack r.F B.val).comp (r.surface b))
  map_add' B C := by
    apply LinearMap.ext
    intro a
    change r.realWords.mkQ (send r.F (r.surface b a) (B.val+C.val)) =
      r.realWords.mkQ (send r.F (r.surface b a) B.val) +
      r.realWords.mkQ (send r.F (r.surface b a) C.val)
    rw [map_add,map_add]
  map_smul' t B := by
    apply LinearMap.ext
    intro a
    change r.realWords.mkQ (send r.F (r.surface b a) (t • B.val)) =
      t • r.realWords.mkQ (send r.F (r.surface b a) B.val)
    rw [map_smul,map_smul]

def family : V →ₗ[ℂ] r.pairSpace →ₗ[ℂ] V →ₗ[ℂ] r.wordQuot where
  toFun := r.trial
  map_add' b c := by
    apply LinearMap.ext
    intro B
    apply LinearMap.ext
    intro a
    change r.realWords.mkQ (send r.F (r.surface (b+c) a) B.val) =
      r.realWords.mkQ (send r.F (r.surface b a) B.val) +
      r.realWords.mkQ (send r.F (r.surface c a) B.val)
    rw [surface_apply,vecMulVec_add,map_add,send_add,map_add]
    rfl
  map_smul' t b := by
    apply LinearMap.ext
    intro B
    apply LinearMap.ext
    intro a
    change r.realWords.mkQ (send r.F (r.surface (t • b) a) B.val) =
      t • r.realWords.mkQ (send r.F (r.surface b a) B.val)
    rw [surface_apply,vecMulVec_smul,map_smul,send_smul,map_smul]
    rfl

theorem family_apply (b : V) (B : r.pairSpace) (a : V) :
    r.family b B a = r.realWords.mkQ (send r.F (r.surface b a) B.val) := rfl

def Mobile (b : V) := ∀ B : r.pairSpace, r.family b B = 0 → ∀ c : V,
  ∃ C : r.pairSpace, (∀ k, r.F.right k B.val = 0 → r.F.right k C.val = 0) ∧
    ∀ u : T, r.shot b C u + send r.F (r.surface c u.1) B.val ∈ r.realWords


theorem shot_family (b : V) (B : r.pairSpace) (t : T) :
    r.realWords.mkQ (r.shot b B t) = r.family b B t.1 := by
  have x : r.realWords.mkQ (send r.F r.X B.val) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr ⟨_,r.pair_le B.property,rfl⟩
  have p : r.realWords.mkQ (send r.F r.P B.val) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr ⟨_,(r.pair_rows (r.mate_eq B)).2,r.mate_eq B⟩
  rw [shot_apply,panel_apply,send_add,send_add,send_smul,send_smul,
    map_add,map_add,map_smul,map_smul,x,p,smul_zero,smul_zero,add_zero,add_zero,family_apply]

theorem choose_mobile {P : V → Prop} (p : General P) :
    ∃ b, P b ∧ r.Mobile b := by
  obtain ⟨b,m,q⟩ := peak p r.family r.supported
  refine ⟨b,m,?_⟩
  intro B h c
  let s := {k | r.F.right k B.val = 0}
  obtain ⟨u,mu,e⟩ := q s B (fun _ a => a) h c
  refine ⟨-u,?_,?_⟩
  · intro k hk
    have z : r.F.right k u.val = 0 := mu k hk
    rw [Submodule.coe_neg,map_neg,z,neg_zero]
  · intro t
    apply (Submodule.Quotient.mk_eq_zero r.realWords).mp
    change r.realWords.mkQ (_ + _) = 0
    rw [map_add,shot_family,map_neg,e,LinearMap.neg_apply,family_apply,neg_add_cancel]

end Rank41.Radial

#print axioms Rank41.Radial.family_apply
