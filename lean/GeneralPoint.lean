import IncidenceCurve

/-!
# Simultaneous support avoidance
Maximize a finite set of open conditions. One part records all nonzero
first reads. The other part records exactly which zero patterns of the
second reads admit a representative detected by y.
-/

noncomputable section
namespace Rank41
open Matrix Filter Topology
variable {ι : Type*} [Fintype ι]

def Detects {K : Type*} [Field K] (F : Square K ι) (y : V4 K) : Prop :=
  ∀ B : M4 K, B ≠ 0 → ∃ C : M4 K, vecMul y C ≠ 0 ∧
    ∀ i, F.right i B = 0 → F.right i C = 0

def Respects {K : Type*} [Field K] (F : Square K ι) (X T : M4 K) : Prop :=
  ∀ i, F.left i X = 0 → F.left i T = 0

structure GeneralPoint {K : Type*} [Field K] (F : Square K ι)
    (i j : ι) (x y d e c : V4 K) : Prop extends Frame (F.left i) (F.left j) x y d e c where
  detects : Detects F y
  inactive : ∀ a b, F.left i (tangent x y a b) = 0 → F.left j (tangent x y a b) = 0 →
    Respects F (vecMulVec x y) (tangent x y a b)

namespace Incidence
variable (F : Square ℂ ι)

def flags (x y : V) : Set (ι ⊕ Set ι) := fun k => match k with
  | Sum.inl i => F.left i (vecMulVec x y) ≠ 0
  | Sum.inr S => ∃ B : M4 ℂ, vecMul y B ≠ 0 ∧ ∀ i ∈ S, F.right i B = 0

theorem persistent {u v : ℂ → V} (hu : Continuous u) (hv : Continuous v) :
    ∀ᶠ t in 𝓝 (0 : ℂ), flags F (u 0) (v 0) ⊆ flags F (u t) (v t) := by
  apply (eventually_all_finite (Set.toFinite _)).mpr
  rintro (i | S) k
  · exact (cont_outer (F.left i) hu hv).continuousAt.eventually_ne k
  · obtain ⟨B,hB,hz⟩ := k
    have ev : ∀ᶠ t in 𝓝 (0 : ℂ), vecMul (v t) B ≠ 0 :=
      (hv.matrix_vecMul continuous_const).continuousAt.eventually_ne hB
    filter_upwards [ev] with t ht using ⟨B,ht,hz⟩

variable {F} {i j : ι} {x y d e c : V}

def MaximalPoint (F : Square ℂ ι) (i j : ι) (x y c : V) : Prop :=
  ∀ u v d' e', Frame (F.left i) (F.left j) u v d' e' c →
    flags F x y ⊆ flags F u v → flags F u v ⊆ flags F x y

theorem maximize (p : Frame (F.left i) (F.left j) x y d e c) :
    ∃ u v d' e', Frame (F.left i) (F.left j) u v d' e' c ∧ MaximalPoint F i j u v c := by
  let S : Set (Set (ι ⊕ Set ι)) :=
    {s | ∃ u v d' e', Frame (F.left i) (F.left j) u v d' e' c ∧ flags F u v = s}
  have ne : S.Nonempty := ⟨_,x,y,d,e,p,rfl⟩
  obtain ⟨s,⟨u,v,d',e',fr,rfl⟩,max⟩ :=
    Set.Finite.exists_maximalFor id S (Set.toFinite _) ne
  exact ⟨u,v,d',e',fr,fun r s f g h => max ⟨r,s,f,g,h,rfl⟩⟩

theorem constant_flags (p : Frame (F.left i) (F.left j) x y d e c)
    (m : MaximalPoint F i j x y c) {a b : V}
    (ha : F.left i (tangent x y a b) = 0) (hn : F.left j (tangent x y a b) = 0) :
    ∀ᶠ t in 𝓝 (0 : ℂ), flags F (path (F.left i) (F.left j) x y d e a b t)
      (step y b t) ⊆ flags F x y := by
  have keep := persistent F (cont_path (F.left i) (F.left j) x y d e a b) (cont_step y b)
  rw [path_zero p,step_zero] at keep
  filter_upwards [regular p ha hn,keep] with t ht hk
  obtain ⟨d',e',fr⟩ := ht
  exact m _ _ d' e' fr hk

def lift (A N : R) (x d e b : V) := -(A (vecMulVec x b) • d + N (vecMulVec x b) • e)

theorem lift_eq {A N : R} (p : Frame A N x y d e c) (b : V) :
    A (tangent x y (lift A N x d e b) b) = 0 ∧ N (tangent x y (lift A N x d e b) b) = 0 := by
  have g (L : R) : L (vecMulVec (lift A N x d e b) y) =
      -(A (vecMulVec x b) * L (vecMulVec d y) + N (vecMulVec x b) * L (vecMulVec e y)) := by
    change evalCol L y (lift A N x d e b) = _
    rw [lift,map_neg,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,evalCol_apply,
      evalCol_apply]
  simp [tangent,g,p.ad,p.ae,p.nd,p.ne]

theorem detects (p : Frame (F.left i) (F.left j) x y d e c)
    (m : MaximalPoint F i j x y c) : Detects F y := by
  intro B hB
  by_cases eq : vecMul y B = 0
  · obtain ⟨b,hb⟩ := detect_row hB
    obtain ⟨ha,hn⟩ := lift_eq p b
    obtain ⟨t,k,ht⟩ := ((eventually_nhdsWithin_of_eventually_nhds
      (s := {0}ᶜ) (constant_flags p m ha hn)).and
      (show ∀ᶠ t in 𝓝[≠] (0 : ℂ), t ≠ 0 from self_mem_nhdsWithin)).exists
    have good : vecMul (step y b t) B ≠ 0 := by
      rw [step,add_vecMul,smul_vecMul,eq,zero_add]
      exact smul_ne_zero ht hb
    exact k (a := Sum.inr {i | F.right i B = 0}) ⟨B,good,fun _ h => h⟩
  · exact ⟨B,eq,fun _ h => h⟩

theorem general (p : Frame (F.left i) (F.left j) x y d e c)
    (m : MaximalPoint F i j x y c) : GeneralPoint F i j x y d e c := by
  refine ⟨p,detects p m,?_⟩
  intro a b ha hn k hz
  refine linear_term p (F.left k) (a := a) (b := b) hz ?_
  filter_upwards [constant_flags p m ha hn] with t ht
  by_contra bad
  exact (show F.left k (vecMulVec x y) ≠ 0 from ht (a := Sum.inl k) bad) hz

end Incidence

theorem choose_general_point (F : Square ℂ ι) (h : Correct F) (hr : Fintype.card ι < 64) :
    ∃ i j x y d e c, GeneralPoint F i j x y d e c := by
  obtain ⟨i,j,x,y,d,e,c,fr⟩ := choose_frame F h hr
  obtain ⟨u,v,d',e',p,m⟩ := Incidence.maximize fr
  exact ⟨i,j,u,v,d',e',c,Incidence.general p m⟩

end Rank41

#print axioms Rank41.choose_general_point
