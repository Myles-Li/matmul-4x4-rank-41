import QuintIntrinsic

/-! # Expressing the intrinsic rank in transverse coordinates -/

noncomputable section
namespace Rank41.Radial.Quint
open Module Matrix Rank41.Incidence Restriction Pencil
open CoefficientRankSum RectangularCompletion

variable {r s : Radial 40}


abbrev Values := (ℂ × ℂ) × (ℂ × ℂ)

def sample (r : Radial 40) (h k : V) : V →ₗ[ℂ] center r h k →ₗ[ℂ] Values where
  toFun z :=
    let F := (evalCol r.A z).prod (evalCol r.N z)
    (F.comp ((LinearMap.fst ℂ V V).domRestrict (center r h k))).prod
      (F.comp ((LinearMap.snd ℂ V V).domRestrict (center r h k)))
  map_add' z w := by
    apply LinearMap.ext
    intro x
    simp only [LinearMap.prod_apply,Function.prod,LinearMap.comp_apply,LinearMap.add_apply,
      evalCol_apply,vecMulVec_add,map_add,Prod.mk_add_mk]
  map_smul' c z := by
    apply LinearMap.ext
    intro x
    simp only [LinearMap.prod_apply,Function.prod,LinearMap.comp_apply,LinearMap.smul_apply,
      evalCol_apply,vecMulVec_smul,map_smul,RingHom.id_apply,Prod.smul_mk]

abbrev index (r : Radial 40) : Selection := (r.i,r.j,r.spectrum)

namespace Independent
variable {h k : V} (a : Independent r s h k)
include a

theorem evaluate_form (l : LabelRead) (z : V) (x : center r h k) :
    evaluate (fixedPart r) l z (form h k x.val) = 0 ↔
    l (vecMulVec x.val.1 z) = 0 ∧ l (vecMulVec x.val.2 z) = 0 := by
  change cut _ (vecMul (entries l *ᵥ z) (project (orthMat (fixedPart r)) (form h k x.val))) = 0 ↔ _
  rw [project_fix (D := orthMat (fixedPart r)) (x := form h k x.val) x.property,cut_zero,
    a.radical_eq a.general,form_eq,vecMul_sub,vecMul_vecMulVec,vecMul_vecMulVec,
    dotProduct_comm _ x.val.2,dotProduct_comm _ x.val.1,← read_outer,← read_outer]
  exact ⟨a.apart,fun ⟨m,n⟩ => by rw [m,n,zero_smul,zero_smul,sub_zero];exact Submodule.zero_mem _⟩

theorem reads (z : V) (x : center r h k) :
    intrinsic r.F (index r) z (form h k x.val) = 0 ↔ sample r h k z x = 0 := by
  change (evaluate (fixedPart r) r.A z (form h k x.val),
    evaluate (fixedPart r) r.N z (form h k x.val)) = (0,0) ↔
    ((r.A (vecMulVec x.val.1 z),r.N (vecMulVec x.val.1 z)),
      (r.A (vecMulVec x.val.2 z),r.N (vecMulVec x.val.2 z))) = ((0,0),(0,0))
  rw [Prod.mk.injEq,a.evaluate_form,a.evaluate_form,Prod.mk.injEq,Prod.mk.injEq,Prod.mk.injEq]
  tauto

theorem evaluate_split (l : LabelRead) (z : V) (M : Mat4) (x : center r h k)
    (m : project (orthMat (fixedPart r)) M - form h k x.val ∈ Block r) :
    evaluate (fixedPart r) l z (form h k x.val) = evaluate (fixedPart r) l z M := by
  change cut _ (vecMul (entries l *ᵥ z) (project (orthMat (fixedPart r)) (form h k x.val))) =
    cut _ (vecMul (entries l *ᵥ z) (project (orthMat (fixedPart r)) M))
  rw [project_fix (D := orthMat (fixedPart r)) (x := form h k x.val) x.property]
  symm
  rw [← sub_eq_zero,← map_sub,cut_zero,a.radical_eq a.general,← vecMul_sub]
  exact m _

theorem same_rank (z : V) : rk (sample r h k z) = rk (intrinsic r.F (index r) z) := by
  let T := intrinsic r.F (index r) z
  let U := T.comp ((form h k).domRestrict (center r h k))
  have eq : LinearMap.range U = LinearMap.range T := by
    apply le_antisymm (LinearMap.range_comp_le_range _ _)
    rintro _ ⟨M,rfl⟩
    obtain ⟨x,e,m⟩ := a.split (project_mem (orthMat (fixedPart r)) M)
    exact ⟨⟨x,e⟩,Prod.ext (a.evaluate_split r.A z M ⟨x,e⟩ m)
      (a.evaluate_split r.N z M ⟨x,e⟩ m)⟩
  change _ = finrank ℂ (LinearMap.range T)
  rw [← eq]
  exact le_antisymm (rk_mono fun x => (a.reads z x).mp) (rk_mono fun x => (a.reads z x).mpr)

end Independent

end Rank41.Radial.Quint

#print axioms Rank41.Radial.Quint.Independent.same_rank
