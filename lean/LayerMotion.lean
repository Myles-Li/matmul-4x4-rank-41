import DecodedLayer

/-! # Moving a subspace with row responses -/

noncomputable section
namespace Rank41.Radial
open Module Matrix Rank41.Incidence
variable {n : ℕ} (r : Radial n)

open Motion

abbrev layerQuot := Words n ⧸ r.layer

def layerTrial (b : V) : r.pairSpace →ₗ[ℂ] V →ₗ[ℂ] r.layerQuot where
  toFun B := r.layer.mkQ.comp ((pack r.F B.val).comp (r.surface b))
  map_add' B C := by
    apply LinearMap.ext
    intro a
    change r.layer.mkQ (send r.F (r.surface b a) (B.val+C.val)) =
      r.layer.mkQ (send r.F (r.surface b a) B.val) +
      r.layer.mkQ (send r.F (r.surface b a) C.val)
    rw [map_add,map_add]
  map_smul' t B := by
    apply LinearMap.ext
    intro a
    change r.layer.mkQ (send r.F (r.surface b a) (t • B.val)) =
      t • r.layer.mkQ (send r.F (r.surface b a) B.val)
    rw [map_smul,map_smul]

def layerFamily : V →ₗ[ℂ] r.pairSpace →ₗ[ℂ] V →ₗ[ℂ] r.layerQuot where
  toFun := r.layerTrial
  map_add' b c := by
    apply LinearMap.ext
    intro B
    apply LinearMap.ext
    intro a
    change r.layer.mkQ (send r.F (r.surface (b+c) a) B.val) =
      r.layer.mkQ (send r.F (r.surface b a) B.val) +
      r.layer.mkQ (send r.F (r.surface c a) B.val)
    rw [surface_apply,vecMulVec_add,map_add,send_add,map_add]
    rfl
  map_smul' t b := by
    apply LinearMap.ext
    intro B
    apply LinearMap.ext
    intro a
    change r.layer.mkQ (send r.F (r.surface (t • b) a) B.val) =
      t • r.layer.mkQ (send r.F (r.surface b a) B.val)
    rw [surface_apply,vecMulVec_smul,map_smul,send_smul,map_smul]
    rfl

theorem layerFamily_apply (b : V) (B : r.pairSpace) (a : V) :
    r.layerFamily b B a = r.layer.mkQ (send r.F (r.surface b a) B.val) := rfl

def Fluid (b : V) := ∀ B : r.pairSpace, r.layerFamily b B = 0 → ∀ c : V,
  ∃ C : r.pairSpace, (∀ k, r.F.right k B.val = 0 → r.F.right k C.val = 0) ∧
    ∀ u : T, r.shot b C u + send r.F (r.surface c u.1) B.val ∈ r.layer


theorem shot_layerFamily (g : r.Covered) (b : V) (B : r.pairSpace) (t : T) :
    r.layer.mkQ (r.shot b B t) = r.layerFamily b B t.1 := by
  have x : r.layer.mkQ (send r.F r.X B.val) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr (r.base_sub g ⟨_,r.pair_le B.property,rfl⟩)
  have p : r.layer.mkQ (send r.F r.P B.val) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr (r.base_sub g ⟨_,(r.pair_rows (r.mate_eq B)).2,r.mate_eq B⟩)
  rw [shot_apply,panel_apply,send_add,send_add,send_smul,send_smul,
    map_add,map_add,map_smul,map_smul,x,p,smul_zero,smul_zero,add_zero,add_zero,layerFamily_apply]

theorem choose_fluid (g : r.Covered) {P : V → Prop} (p : General P) :
    ∃ b, P b ∧ r.Fluid b := by
  obtain ⟨b,m,q⟩ := peak p r.layerFamily r.supported
  refine ⟨b,m,?_⟩
  intro B h c
  let s := {k | r.F.right k B.val = 0}
  obtain ⟨u,mu,e⟩ := q s B (fun _ a => a) h c
  refine ⟨-u,?_,?_⟩
  · intro k hk
    have z : r.F.right k u.val = 0 := mu k hk
    rw [Submodule.coe_neg,map_neg,z,neg_zero]
  · intro t
    apply (Submodule.Quotient.mk_eq_zero r.layer).mp
    change r.layer.mkQ (_ + _) = 0
    rw [map_add,shot_layerFamily _ g,map_neg,e,LinearMap.neg_apply,layerFamily_apply,neg_add_cancel]

theorem normal_fluid (cov : r.Covered) {P : V → Prop} (g : General P) :
    ∃ b, P b ∧ r.Normal b ∧ r.Fluid b := by
  classical
  let κ := {s : Set (Fin n) // r.allBlind s ≠ ⊥}
  have ne : (⊤ : Submodule ℂ (perp r.y)) ≠ ⊥ := by
    intro e
    have d := congrArg (fun H : Submodule ℂ (perp r.y) => finrank ℂ H) e
    rw [finrank_top,perp_dim r.g.toFrame.right_ne,finrank_bot] at d
    contradiction
  let L : Option κ → Submodule ℂ (perp r.y)
    | none => ⊤
    | some s => r.allBlind s.val
  have h (i) : L i ≠ ⊥ := by
    cases i with
    | none => exact ne
    | some s => exact s.property
  choose z hz nz using fun i => Submodule.exists_mem_ne_zero_of_ne_bot (h i)
  let Q := fun i => perp (z i).val
  have a (i) : Q i ≠ ⊤ := by
    have f := perp_dim (show (z i).val ≠ 0 from fun e => nz i (Subtype.ext e))
    intro e
    change finrank ℂ (Q i) = 3 at f
    rw [e,finrank_top,dimV] at f
    contradiction
  obtain ⟨b,⟨hb,m⟩,p⟩ := r.choose_fluid cov (g.avoid Q a)
  have t (i) : b ⬝ᵥ (z i).val ≠ 0 := by rw [dotProduct_comm]; exact m i
  refine ⟨b,hb,⟨⟨_,(z none).property,t none⟩,?_⟩,p⟩
  intro s hs
  exact ⟨_,hz (some ⟨s,hs⟩),t (some ⟨s,hs⟩)⟩



def ordinary (b : V) := r.onPlane b ⊓ LinearMap.ker (r.layerFamily b)

theorem ordinary_shot (g : r.Covered) {b : V} {B : r.pairSpace}
    (h : B ∈ r.ordinary b) (t : T) : r.shot b B t ∈ r.layer := by
  apply (Submodule.Quotient.mk_eq_zero _).mp
  change r.layer.mkQ (r.shot b B t) = 0
  rw [r.shot_layerFamily g,show r.layerFamily b B = 0 from h.2,LinearMap.zero_apply]

theorem ordinary_iff (g : r.Covered) {b : V} {B : r.pairSpace} :
    B ∈ r.ordinary b ↔ B ∈ r.onPlane b ∧ ∀ t : T, r.shot b B t ∈ r.layer := by
  refine ⟨fun h => ⟨h.1,r.ordinary_shot g h⟩,?_⟩
  rintro ⟨h,l⟩
  refine ⟨h,LinearMap.mem_ker.mpr ?_⟩
  apply LinearMap.ext
  intro a
  have e := (Submodule.Quotient.mk_eq_zero _).mpr (l (a,0,0))
  change r.layer.mkQ (r.shot b B (a,0,0)) = 0 at e
  rw [r.shot_layerFamily g] at e
  exact e

end Rank41.Radial

#print axioms Rank41.Radial.normal_fluid
#print axioms Rank41.Radial.ordinary_iff
