import BlockSplit

/-! # Lossless projection when a whole rank-one fibre is absent -/

noncomputable section
namespace Rank41.Restriction
open Module Matrix Rank41.Incidence

open CoefficientRankSum RectangularCompletion


variable {ι : Type} [Fintype ι] {F : Square ℂ ι} {D H : Submodule ℂ V}

def post (K : Mat4) : Mat4 →ₗ[ℂ] Mat4 where
  toFun B := K * B
  map_add' := Matrix.mul_add _
  map_smul' := fun _ _ => Matrix.mul_smul _ _ _

def pre (K : Mat4) : Mat4 →ₗ[ℂ] Mat4 where
  toFun M := M * K
  map_add' := fun M N => Matrix.add_mul M N _
  map_smul' := fun _ _ => Matrix.smul_mul _ _ _

variable {T : Submodule ℂ Mat4} {x : V}

theorem project (c : CorrectOn F T) (K : Mat4) (nj : Function.Injective ((post K).domRestrict T)) :
    ∃ G : Square ℂ ι, CorrectOn G (T.map (post K)) := by
  obtain ⟨r,e⟩ := ((post K).domRestrict T).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr nj)
  refine ⟨⟨fun i => (F.left i).comp (pre K),fun i => (F.right i).comp (T.subtype.comp r),
    F.output⟩,?_⟩
  rintro _ ⟨B,hB,rfl⟩ M
  have a : (r (post K B)).val = B := congrArg Subtype.val (LinearMap.congr_fun e ⟨B,hB⟩)
  change F.eval (M * K) (r (post K B)).val = M * (K * B)
  rw [a,c _ hB,Matrix.mul_assoc]

theorem drop (c : CorrectOn F T) (col : T ≤ columnsIn D)
    (hx : x ∈ D) (nx : x ≠ 0) (m : fiber T x = ⊥) :
    ∃ (G : Square ℂ ι) (U : Submodule ℂ Mat4) (P : Submodule ℂ V),
      CorrectOn G U ∧ U ≤ columnsIn P ∧ finrank ℂ U = finrank ℂ T ∧
      finrank ℂ P + 1 = finrank ℂ D := by
  obtain ⟨r,hr⟩ := normalized_dot nx
  let P := D ⊓ perp r
  have k : P < D := lt_of_le_of_ne inf_le_left (fun e => by
    have u : x ∈ P := e.symm ▸ hx
    have v : r ⬝ᵥ x = 0 := u.2
    rw [dotProduct_comm,hr] at v
    exact one_ne_zero v)
  have l := Submodule.finrank_lt_finrank_of_lt k
  have h : finrank ℂ D ≤ finrank ℂ P + 1 := off_dim D r
    (fun e => by rw [e,dotProduct_zero] at hr; exact zero_ne_one hr)
  let K := (1 : Mat4) - vecMulVec x r
  have nj : Function.Injective ((post K).domRestrict T) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro B hb
    have e : ((1 : Mat4) - vecMulVec x r) * B.val = 0 := hb
    rw [Matrix.sub_mul,Matrix.one_mul,vecMulVec_mul,sub_eq_zero] at e
    have v : vecMul r B.val ∈ fiber T x :=
      (mem_fiber _).mpr (by rw [← e]; exact B.property)
    rw [m,Submodule.mem_bot] at v
    exact Subtype.ext (e.trans (by rw [v,vecMulVec_zero]; rfl))
  obtain ⟨G,g⟩ := project c K nj
  refine ⟨G,_,P,g,?_,?_,Nat.le_antisymm l h⟩
  · rintro _ ⟨B,hB,rfl⟩ v
    change (K * B) *ᵥ v ∈ P
    rw [← mulVec_mulVec]
    unfold K
    rw [sub_mulVec,one_mulVec,outer_apply]
    refine ⟨D.sub_mem (col hB v) (D.smul_mem _ hx),?_⟩
    change r ⬝ᵥ (_ - _) = 0
    rw [dotProduct_sub,dotProduct_smul,dotProduct_comm r x,hr,smul_eq_mul,mul_one,sub_self]
  · rw [← LinearMap.range_domRestrict]
    exact LinearMap.finrank_range_of_inj nj

end Rank41.Restriction

#print axioms Rank41.Restriction.drop
