import OriginalCosts
import NiceChart

/-! # Physical column support and a second column with many row directions -/

noncomputable section
namespace Rank41.Restriction
open Module Matrix Rank41.Incidence

open CoefficientRankSum RectangularCompletion


variable {ι : Type} [Fintype ι] {F : Square ℂ ι} {D H : Submodule ℂ V}

open Pencil

def carrier (T : Submodule ℂ Mat4) :=
  Submodule.span ℂ {x | ∃ B ∈ T, ∃ v : V, B *ᵥ v = x}

theorem all_columns (T : Submodule ℂ Mat4) : T ≤ columnsIn (carrier T) :=
  fun B b v => Submodule.subset_span ⟨B,b,v,rfl⟩

theorem carrier_le {T : Submodule ℂ Mat4} (l : T ≤ columnsIn D) : carrier T ≤ D := by
  apply Submodule.span_le.mpr
  rintro _ ⟨B,b,v,rfl⟩
  exact l b v

theorem outer_in_carrier {T : Submodule ℂ Mat4} {z u : V} (nz : u ≠ 0)
    (hu : vecMulVec z u ∈ T) : z ∈ carrier T := by
  obtain ⟨v,hv⟩ := normalized_dot nz
  have h := all_columns T hu v
  rwa [outer_apply,hv,one_smul] at h

theorem extra_column {T : Submodule ℂ Mat4} (d : finrank ℂ D < finrank ℂ (carrier T)) :
    ∃ (q : V) (B : Mat4), B ∈ T ∧ q ∈ ann D ∧ vecMul q B ≠ 0 := by
  by_contra! bad
  have l : T ≤ columnsIn D := by
    intro B b v
    rw [← ann_ann D]
    apply ann_iff.mpr
    intro q hq
    rw [dotProduct_comm,dotProduct_mulVec,bad q B b hq,zero_dotProduct]
  exact (Nat.not_le.mpr d) (Submodule.finrank_mono (carrier_le l))

variable (F) (s : Finset ι)
def freeInputs : Submodule ℂ Mat4 where
  carrier := {B | ∀ i ∈ s, F.right i B = 0}
  zero_mem' := fun _ _ => map_zero _
  add_mem' := fun ha hb i hi => by rw [map_add,ha i hi,hb i hi,add_zero]
  smul_mem' := fun c _ ha i hi => by rw [map_smul,ha i hi,smul_zero]

abbrev ground := carrier (freeInputs F s)

omit [Fintype ι] in
theorem iso_ground : isolated F (ground F s) s = freeInputs F s := by
  ext B
  rw [isolated_iff]
  exact ⟨fun h => h.2,fun h => ⟨all_columns _ h,h⟩⟩

theorem kill_ground (h : Correct F) {M : Mat4} (z : ∀ i ∉ s, F.left i M = 0) :
    M.transpose ∈ columnsIn (ann (ground F s)) := by
  apply (off_iff _ _).mpr
  suffices ground F s ≤ LinearMap.ker M.mulVecLin by exact fun x hx => this hx
  apply Submodule.span_le.mpr
  rintro _ ⟨B,b,v,rfl⟩
  have t : send F M B = 0 := by
    funext i
    by_cases hi : i ∈ s
    · rw [send_apply,show F.right i B = 0 from b i hi,mul_zero]; rfl
    · simp [z _ hi]
  have e := recover F h M B
  rw [t,map_zero] at e
  change M *ᵥ B *ᵥ v = 0
  rw [mulVec_mulVec,← e,zero_mulVec]

end Rank41.Restriction

#print axioms Rank41.Restriction.kill_ground
#print axioms Rank41.Restriction.extra_column
