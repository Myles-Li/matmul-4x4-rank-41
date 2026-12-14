import WeightedReads

/-! # Row and column support dimensions of a matrix space -/
noncomputable section
namespace Rank41
open Module Matrix

variable {K : Type*} [Field K]

def rowsIn (H : Submodule K (V4 K)) : Submodule K (M4 K) where
  carrier := {B | ∀ z : V4 K, vecMul z B ∈ H}
  zero_mem' := by intro z; rw [vecMul_zero]; exact H.zero_mem
  add_mem' := by
    intro B C h k z
    rw [vecMul_add]
    exact H.add_mem (h z) (k z)
  smul_mem' := by
    intro c B h z
    rw [vecMul_smul]
    exact H.smul_mem _ (h z)

theorem outer_rows {H : Submodule K (V4 K)} (u : V4 K) {t : V4 K} (ht : t ∈ H) :
    vecMulVec u t ∈ rowsIn H := by
  intro z
  rw [vecMul_vecMulVec]
  exact H.smul_mem _ ht

theorem row_ceiling (H : Submodule K (V4 K)) :
    finrank K (rowsIn H) ≤ 4 * finrank K H := by
  let f : rowsIn H →ₗ[K] (Fin 4 → H) :=
    LinearMap.pi fun i => ((atRow (Pi.single i 1)).comp (rowsIn H).subtype).codRestrict H
      (fun B => B.property _)
  have inj : Function.Injective f := by
    intro B C eq
    apply Subtype.ext
    ext i j
    have e : vecMul (Pi.single i 1) B.val = vecMul (Pi.single i 1) C.val :=
      congrArg Subtype.val (congrFun eq i)
    simpa using congrFun e j
  simpa [Module.finrank_pi_fintype] using LinearMap.finrank_le_finrank_of_injective inj

theorem row_capacity (H : Submodule K (V4 K)) {y : V4 K} (hy : y ≠ 0) :
    finrank K (rowsIn H ⊓ RowsOff y : Submodule K (M4 K)) ≤ 3 * finrank K H := by
  let f := ((atRow y).comp (rowsIn H).subtype).codRestrict H (fun B => B.property _)
  obtain ⟨d,hd⟩ := normalized_dot hy
  have surj : Function.Surjective f := by
    intro t
    refine ⟨⟨vecMulVec d t.val,outer_rows _ t.property⟩,Subtype.ext ?_⟩
    change vecMul y (vecMulVec d t.val) = t.val
    rw [vecMul_vecMulVec,hd,one_smul]
  have k := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr surj,finrank_top] at k
  have eq : Submodule.map (rowsIn H).subtype (LinearMap.ker f) = rowsIn H ⊓ RowsOff y := by
    rw [← Submodule.map_comap_subtype]
    congr 1
    ext B
    rw [LinearMap.mem_ker,Submodule.mem_comap,LinearMap.mem_ker]
    exact ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩
  have b := Submodule.finrank_map_le (rowsIn H).subtype (LinearMap.ker f)
  rw [eq] at b
  have a := row_ceiling H
  omega

def dotLeft (y : V4 K) : V4 K →ₗ[K] K := dotProductBilin K K y
abbrev perp (y : V4 K) := LinearMap.ker (dotLeft y)

theorem perp_dim {y : V4 K} (hy : y ≠ 0) : finrank K (perp y) = 3 := by
  obtain ⟨d,hd⟩ := normalized_dot hy
  have surj : Function.Surjective (dotLeft y) := by
    intro a
    refine ⟨a • d,?_⟩
    rw [map_smul,show dotLeft y d = 1 from hd,smul_eq_mul,mul_one]
  have z := (dotLeft y).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr surj,finrank_top,finrank_self] at z
  have eq : finrank K (V4 K) = 4 := by simp [V4]
  rw [eq] at z
  unfold perp
  omega

theorem cross_nonzero {Y F G : Submodule K (M4 K)} (f : F ≤ Y) (g : G ≤ Y)
    (gt : finrank K Y < finrank K F + finrank K G) :
    ∃ B ∈ F, B ∈ G ∧ B ≠ 0 := by
  have ne : F ⊓ G ≠ ⊥ := by
    intro eq
    have h := Submodule.finrank_sup_add_finrank_inf_eq F G
    rw [eq,finrank_bot,add_zero] at h
    have k := Submodule.finrank_mono (sup_le f g)
    omega
  obtain ⟨B,⟨b,c⟩,d⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
  exact ⟨B,b,c,d⟩

theorem large_meets_line {y : V4 K} (hy : y ≠ 0) (F : Submodule K (M4 K))
    (f : F ≤ RowsOff y) (lb : 10 ≤ finrank K F) {v : V4 K} (hv : v ≠ 0) :
    ∃ u, vecMulVec u v ∈ F ∧ vecMulVec u v ≠ 0 := by
  let L := (colOuter v).comp (perp y).subtype
  have inj : Function.Injective L := by
    apply (injective_iff_map_eq_zero L).mpr
    intro z eq
    change vecMulVec z.val v = 0 at eq
    exact Subtype.ext ((vecMulVec_eq_zero.mp eq).resolve_right hv)
  have sub : LinearMap.range L ≤ RowsOff y := by
    rintro _ ⟨z,rfl⟩
    change vecMul y (vecMulVec z.val v) = 0
    rw [vecMul_vecMulVec,show y ⬝ᵥ z.val = 0 from z.property,zero_smul]
  have rank : finrank K (LinearMap.range L) = 3 := by
    rw [LinearMap.finrank_range_of_inj inj,perp_dim hy]
  obtain ⟨B,h,⟨z,rfl⟩,bn⟩ := cross_nonzero f sub (by rw [rowsOff_dim hy,rank]; omega)
  exact ⟨z.val,h,bn⟩

end Rank41

#print axioms Rank41.row_capacity
#print axioms Rank41.large_meets_line
