import ExtraExtend

/-! # Splitting the thirteen-dimensional simultaneous kernel -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter

variable {n : ℕ} {r : Radial n} {b : V} {B : r.pairSpace} {w : Words n}


structure Split (r : Radial n) where
  k : Words n
  β : Words n →ₗ[ℂ] ℂ
  mem : k ∈ r.simult
  one : β k = 1
  kills : ∀ w ∈ r.realWords, β w = 0
  rem : ∀ w ∈ r.simult, w - β w • k ∈ r.realWords

theorem split_exists (d : finrank ℂ r.simult = 13) : Nonempty (Split r) := by
  obtain ⟨u,hu,nu⟩ := SetLike.exists_of_lt (lt_of_le_of_ne r.real_sub (by
    intro e; rw [← e,r.dim_real] at d; contradiction))
  obtain ⟨l,nl,k⟩ := Submodule.exists_le_ker_of_notMem nu
  let β := (l u)⁻¹ • l
  have one : β u = 1 := inv_mul_cancel₀ nl
  have p (x) (hx : x ∈ r.realWords) : β x = 0 := by
    rw [show β = _ • l from rfl,LinearMap.smul_apply,show l x = 0 from k hx,smul_zero]
  refine ⟨⟨u,β,hu,one,p,?_⟩⟩
  have lt : r.simult ⊓ LinearMap.ker β < r.simult := lt_of_le_of_ne inf_le_left (by
    intro e
    have m : β u = 0 := (show u ∈ r.simult ⊓ LinearMap.ker β from e.ge hu).2
    exact zero_ne_one (m.symm.trans one))
  have q := Submodule.finrank_lt_finrank_of_lt lt
  have eq : r.realWords = r.simult ⊓ LinearMap.ker β :=
    Submodule.eq_of_le_of_finrank_le (le_inf r.real_sub (fun _ h => p _ h))
      (by rw [r.dim_real]; omega)
  intro x hx
  rw [eq]
  exact ⟨r.simult.sub_mem hx (r.simult.smul_mem _ hu),
    LinearMap.mem_ker.mpr (by rw [map_sub,map_smul,one,smul_eq_mul,mul_one,sub_self])⟩

namespace Split
variable (s : Split r)

def K : V →ₗ[ℂ] Operator where
  toFun b := r.sweep b s.k
  map_add' b c := by
    apply LinearMap.ext
    intro a
    change r.readOut (r.surface (b+c) a) s.k =
      r.readOut (r.surface b a) s.k + r.readOut (r.surface c a) s.k
    rw [surface_apply,vecMulVec_add,map_add,map_add,LinearMap.add_apply]
    rfl
  map_smul' t b := by
    apply LinearMap.ext
    intro a
    change r.readOut (r.surface (t • b) a) s.k = t • r.readOut (r.surface b a) s.k
    rw [surface_apply,vecMulVec_smul,map_smul,map_smul,LinearMap.smul_apply]
    rfl

def body : Words n →ₗ[ℂ] Mat4 := r.splitWord.comp (LinearMap.id - s.β.smulRight s.k)

theorem decomp (hw : w ∈ r.simult) :
    vecMul r.y (s.body w) = 0 ∧ send r.F r.X (s.body w) + s.β w • s.k = w := by
  obtain ⟨M,h,e⟩ := r.in_real.mp (s.rem _ hw)
  change vecMul r.y (r.splitWord (w - s.β w • s.k)) = 0 ∧
    send r.F r.X (r.splitWord (w - s.β w • s.k)) + s.β w • s.k = w
  rw [← e,r.splitWord_eq,e,sub_add_cancel]
  exact ⟨h,rfl⟩

theorem act (g : r.Covered) (hw : w ∈ r.simult) (b x : V) :
    r.decode (r.surface b x) w = vecMulVec x (vecMul b (s.body w)) + s.β w • s.K b x := by
  have a := congrArg (r.decode (r.surface b x)) (s.decomp hw).2.symm
  rw [map_add,map_smul,r.decode_x _ (r.surface_off g _ _),
    r.surface_mul _ _ _ (s.decomp hw).1] at a
  exact a

end Split

end Rank41.Extra

#print axioms Rank41.Extra.split_exists
#print axioms Rank41.Extra.Split.act
