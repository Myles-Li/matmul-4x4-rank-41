import BlockSplit

/-! # Projecting a set of original outputs away from its common row space -/

noncomputable section
namespace Rank41.Restriction
open Module Matrix Rank41.Incidence

open CoefficientRankSum RectangularCompletion


variable {ι : Type} [Fintype ι] {F : Square ℂ ι} {D H : Submodule ℂ V}

def turn (F : Square ℂ ι) := (reflect (reflect F).transpose).transpose

theorem turn_correct (h : Correct F) : Correct (turn F) :=
  transpose_correct (reflect_correct _ (transpose_correct (reflect_correct _ h)))

omit [Fintype ι] in
theorem turn_read (F : Square ℂ ι) (i : ι) (B : Mat4) :
    (turn F).right i B = pairing (F.output i) B.transpose := rfl

def projectOut (H : Submodule ℂ V) : Mat4 →ₗ[ℂ] (columnsIn H →ₗ[ℂ] ℂ) where
  toFun M := ((pairing M).comp trMat).domRestrict (columnsIn H)
  map_add' M N := by
    apply LinearMap.ext
    intro b
    change pairing (M+N) b.val.transpose = pairing M b.val.transpose + pairing N b.val.transpose
    rw [pairing_swap,map_add,pairing_swap M,pairing_swap N]
  map_smul' c M := by
    apply LinearMap.ext
    intro b
    change pairing (c • M) b.val.transpose = c • pairing M b.val.transpose
    rw [pairing_swap,map_smul,pairing_swap M]

theorem project_rank {κ : Type} [Fintype κ] (G : Square ℂ κ) :
    rk ((projectOut (ann (pool G))).domRestrict (LinearMap.range (out G))) +
      4 * finrank ℂ (pool G) ≤ rk (out G) := by
  let U := LinearMap.range (out G)
  let H := ann (pool G)
  let L := (projectOut H).domRestrict U
  have cov (a w : V) (hw : w ∈ pool G) :
      vecMulVec a w ∈ (LinearMap.ker L).map U.subtype := by
    refine ⟨⟨_,hw a⟩,?_,rfl⟩
    apply LinearMap.mem_ker.mpr
    apply LinearMap.ext
    intro B
    change pairing (vecMulVec a w) B.val.transpose = 0
    rw [pairing_swap,pairing_outer]
    have e := (off_iff (pool G) B.val.transpose).mp (by rw [transpose_transpose]; exact B.property)
    rw [e w hw,dotProduct_zero]
  have e := covers_block _ _ cov
  rw [Submodule.finrank_map_subtype_eq] at e
  exact (Nat.add_le_add_left e _).trans L.finrank_range_add_finrank_ker.le

theorem read_dimension {X : Type} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    {κ : Type} [Fintype κ] (S : Submodule ℂ (X →ₗ[ℂ] ℂ))
    (L : X →ₗ[ℂ] (κ → ℂ)) (le : ∀ i, (LinearMap.proj i).comp L ∈ S) :
    rk L ≤ finrank ℂ S := by
  let f : X →ₗ[ℂ] S →ₗ[ℂ] ℂ := S.subtype.flip
  have a : rk L ≤ rk f := by
    apply rk_mono
    intro x h
    funext i
    exact LinearMap.congr_fun h ⟨_,le i⟩
  have b := Submodule.finrank_le (LinearMap.range f)
  rw [finrank_linearMap,finrank_self,mul_one] at b
  exact a.trans b

omit [Fintype ι] in
theorem inherited_rank {κ : Type} [Fintype κ] {G : Square ℂ κ} (e : Inherited F G) :
    ∃ t : Finset ι, t.card = Fintype.card κ ∧
      rk (visible (turn F) (ann (pool G)) t) + 4 * finrank ℂ (pool G) ≤ rk (out G) := by
  classical
  obtain ⟨j,h⟩ := e
  let t := Finset.univ.map j
  let U := LinearMap.range (out G)
  let L := (projectOut (ann (pool G))).domRestrict U
  refine ⟨t,by simp [t],?_⟩
  apply le_trans _ (project_rank G)
  apply Nat.add_le_add_right
  apply read_dimension (LinearMap.range L)
  rintro ⟨i,hi⟩
  obtain ⟨k,_,rfl⟩ := Finset.mem_map.mp hi
  have v : F.output (j k) ∈ U := by
    rw [← h k]
    exact ⟨Pi.single k 1,by simp [out,Pi.single_apply]⟩
  exact ⟨⟨_,v⟩,rfl⟩

end Rank41.Restriction

#print axioms Rank41.Restriction.inherited_rank
#print axioms Rank41.Restriction.turn_correct
