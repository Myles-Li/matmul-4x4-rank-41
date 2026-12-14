import OuterFiber

/-! # Keeping zero reads along every column motion -/

noncomputable section
namespace Rank41.Restriction
open Module Matrix Rank41.Incidence

open CoefficientRankSum RectangularCompletion

open Filter Motion


variable {ι : Type} [Fintype ι] {G : Square ℂ ι} {D : Submodule ℂ V}
    {T : Submodule ℂ Mat4} {x y : V}

def Stays (G : Square ℂ ι) (B C : Mat4) :=
  ∀ i, G.right i B = 0 → G.right i C = 0

structure Point (G : Square ℂ ι) (D : Submodule ℂ V) (T : Submodule ℂ Mat4)
    (x y : V) : Prop where
  col : x ∈ D
  nx : x ≠ 0
  row : y ∈ fiber T x
  ny : y ≠ 0
  vert : ∀ p ∈ fiber T x, Stays G (vecMulVec x y) (vecMulVec x p)
  lift : ∀ z ∈ D, ∃ v : V, vecMulVec z y - vecMulVec x v ∈ T ∧
    Stays G (vecMulVec x y) (vecMulVec z y - vecMulVec x v)

variable (G D T)

def silent (s : Set ι) : Submodule ℂ Mat4 where
  carrier := {B | B ∈ T ∧ ∀ i ∈ s, G.right i B = 0}
  zero_mem' := ⟨T.zero_mem,fun i _ => map_zero _⟩
  add_mem' := fun ha hb => ⟨T.add_mem ha.1 hb.1,fun i hi => by
    rw [map_add,ha.2 i hi,hb.2 i hi,add_zero]⟩
  smul_mem' := fun c _ ha => ⟨T.smul_mem _ ha.1,fun i hi => by
    rw [map_smul,ha.2 i hi,smul_zero]⟩

def mask (s : Set ι) : D →ₗ[ℂ] V →ₗ[ℂ] Mat4 ⧸ silent G T s where
  toFun a := (silent G T s).mkQ.comp (rowOuter a.val)
  map_add' a b := by
    apply LinearMap.ext
    intro v
    exact (congrArg (silent G T s).mkQ (add_vecMulVec a.val b.val v)).trans (map_add _ _ _)
  map_smul' c a := by
    apply LinearMap.ext
    intro v
    exact (congrArg (silent G T s).mkQ (smul_vecMulVec c a.val v)).trans (map_smul _ _ _)

theorem regular (d : 0 < finrank ℂ D) :
    ∃ x ∈ D, x ≠ 0 ∧ (0 < finrank ℂ (fiber T x) → ∃ y, Point G D T x y) := by
  classical
  have : Nontrivial D := Module.finrank_pos_iff.mp d
  obtain ⟨u,nu⟩ := exists_ne (0 : D)
  obtain ⟨a,na,k⟩ := ordinary (mask G D T) u nu
  let x := a.val
  have nx : x ≠ 0 := fun e => na (Subtype.ext e)
  refine ⟨x,a.property,nx,?_⟩
  intro p
  let H := fiber T x
  let R (i : ι) := LinearMap.ker (((G.right i).comp (rowOuter x)).domRestrict H)
  obtain ⟨w,nw,f⟩ := general_vector p R
  refine ⟨w.val,a.property,nx,w.property,fun e => nw (Subtype.ext e),?_,?_⟩
  · intro q hq i hi
    have j := f i hi
    exact (show (⟨q,hq⟩ : H) ∈ R i from j.symm ▸ Submodule.mem_top)
  intro z hz
  let s := {i | G.right i (vecMulVec x w.val) = 0}
  have t : mask G D T s a w.val = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr ⟨w.property,fun _ h => h⟩
  obtain ⟨v,hv⟩ := k s _ t ⟨z,hz⟩
  have e : (silent G T s).mkQ (vecMulVec z w.val - vecMulVec x v) = 0 := by
    rw [map_sub,sub_eq_zero]
    exact hv.symm
  exact ⟨v,(Submodule.Quotient.mk_eq_zero _).mp e⟩

end Rank41.Restriction

#print axioms Rank41.Restriction.regular
