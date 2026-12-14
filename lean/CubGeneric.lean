import ChartForty

/-! # Generic fibres of the supported spaces on the chosen hyperplane -/

noncomputable section
namespace Rank41.Cub
open Module Matrix Rank41.Incidence
open CoefficientRankSum RectangularCompletion Restriction Pencil
open scoped Classical

variable {ι : Type} (F : Square ℂ ι)

def reads (s : Finset ι) := maskRows F.transpose (s : Set ι)

theorem reads_dim (s : Finset ι) (z : V) :
    rk (reads F s z) + finrank ℂ (fiber (freeInputs F s) z) = 4 := by
  have e : LinearMap.ker (reads F s z) = fiber (freeInputs F s) z := by
    ext w
    rw [LinearMap.mem_ker,mem_fiber]
    constructor
    · intro h i hi
      have t : F.transpose.left i (vecMulVec w z) = 0 := by
        simpa [reads,maskRows,hi] using congrFun h i
      change F.right i (trMat (vecMulVec w z)) = 0 at t
      rwa [tr_outer] at t
    intro h
    funext i
    by_cases hi : i ∈ s
    · have t : F.transpose.left i (vecMulVec w z) = 0 := by
        change F.right i (trMat (vecMulVec w z)) = 0
        rw [tr_outer,h i hi]
      simpa [reads,maskRows,hi] using t
    simp [reads,maskRows,hi]
  rw [← e]
  exact (reads F s z).finrank_range_add_finrank_ker.trans dimV

/-- An alternating section through a point of maximum rank. -/
theorem section_exists (s : Finset ι) :
    ∃ L : V →ₗ[ℂ] V, (∀ y, L y ∈ ground F s ⊓ perp y) ∧
      (2 ≤ finrank ℂ (ground F s) →
        ∀ x ∈ ground F s, ∃ y, rk (reads F s x) ≤ rk (reads F s (L y))) := by
  by_cases d : 2 ≤ finrank ℂ (ground F s)
  · let D := ground F s
    let r (x : V) : Fin 5 := ⟨rk (reads F s x),
      Nat.lt_succ_of_le ((reads F s x).finrank_range_le.trans dimV.le)⟩
    let E := r '' (D : Set V)
    obtain ⟨_,⟨z,hz,rfl⟩,m⟩ := Set.Finite.exists_maximal (Set.toFinite E)
      ⟨_,0,D.zero_mem,rfl⟩
    by_cases nz : z = 0
    · exact ⟨0,fun y => Submodule.zero_mem _,fun _ x hx =>
        ⟨0,by rw [← show z = (0 : V →ₗ[ℂ] V) 0 from nz]
              exact le_of_not_gt fun h => (not_le.mpr h) (m ⟨_,hx,rfl⟩ h.le)⟩⟩
    obtain ⟨w,hw,nw⟩ := away d nz
    obtain ⟨_,b,t⟩ := tests nz nw
    let L := (dotLeft w).smulRight z - (dotLeft z).smulRight w
    have f (y : V) : L y = (w ⬝ᵥ y) • z - (z ⬝ᵥ y) • w := rfl
    refine ⟨L,fun y => ⟨D.sub_mem (D.smul_mem _ hz) (D.smul_mem _ hw),?_⟩,?_⟩
    · change y ⬝ᵥ L y = 0
      rw [f,dotProduct_sub,dotProduct_smul,dotProduct_smul,dotProduct_comm y z,
        dotProduct_comm y w,smul_eq_mul,smul_eq_mul,mul_comm,sub_self]
    intro _ x hx
    refine ⟨b,?_⟩
    rw [f,dotProduct_comm w b,dotProduct_comm z b,t.ae,t.ne,one_smul,zero_smul,sub_zero]
    exact le_of_not_gt fun h => (not_le.mpr h) (m ⟨_,hx,rfl⟩ h.le)
  exact ⟨0,fun _ => Submodule.zero_mem _,fun h => (d h).elim⟩

def sectionMap (s : Finset ι) := (section_exists F s).choose

variable [Fintype ι]

def Generic : V → Prop := MaximalAt (fun s => (reads F s).comp (sectionMap F s))

theorem selectable : Selectable (Generic F) :=
  choose_ranks (fun s => (reads F s).comp (sectionMap F s))

variable {F} {y : V}

theorem Generic.full (g : Generic F y) (s : Finset ι)
    (d : 2 ≤ finrank ℂ (ground F s)) {m : ℕ}
    (b : ∀ z ∈ ground F s ⊓ perp y, m ≤ finrank ℂ (fiber (freeInputs F s) z)) :
    ∀ x ∈ ground F s, m ≤ finrank ℂ (fiber (freeInputs F s) x) := by
  intro x hx
  have p := (section_exists F s).choose_spec
  obtain ⟨w,hw⟩ := p.2 d x hx
  have k : rk (reads F s x) ≤ rk (reads F s (sectionMap F s y)) := hw.trans (g s w)
  have j := b (sectionMap F s y) (p.1 y)
  have a := reads_dim F s x
  have c := reads_dim F s (sectionMap F s y)
  omega

end Rank41.Cub

#print axioms Rank41.Cub.selectable
#print axioms Rank41.Cub.Generic.full
