import VerticalRadial

/-! # Extending a pair of subspaces whose products vanish on every label -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r} {d : Chart t}
open CoefficientRankSum RectangularCompletion


variable {K : Submodule ℂ Mat4} {J : Submodule ℂ V} {z : V}

structure Blind (r : Radial 40) (z : V) (K : Submodule ℂ Mat4) (J : Submodule ℂ V) : Prop where
  enough : 10 ≤ finrank ℂ K + finrank ℂ J
  kills : ∀ M ∈ K, ∀ j ∈ J, send r.F M (vecMulVec z j) = 0

def Reads (r : Radial 40) (z : V) (K : Submodule ℂ Mat4) (R : Mat4 →ₗ[ℂ] V) (w : Words 40) :=
  ∀ i, ∀ M ∈ K, r.F.left i M ≠ 0 → ∀ N ∈ K, r.F.left i N * w i = r.F.right i (vecMulVec z (R N))

theorem subspace_count (K : Submodule ℂ Mat4) (J : Submodule ℂ V) (R : Mat4 →ₗ[ℂ] V) :
    finrank ℂ (K ⊓ J.comap R : Submodule ℂ Mat4) + finrank ℂ (J ⊔ K.map R : Submodule ℂ V) =
      finrank ℂ K + finrank ℂ J := by
  have h : (K ⊓ J.comap R).map R = J ⊓ K.map R := by
    apply le_antisymm
    · rintro _ ⟨x,⟨k,j⟩,rfl⟩
      exact ⟨j,x,k,rfl⟩
    rintro _ ⟨j,x,k,rfl⟩
    exact ⟨x,⟨k,j⟩,rfl⟩
  have q : J.comap R ⊓ LinearMap.ker R = LinearMap.ker R :=
    inf_eq_right.mpr fun x e => show R x ∈ J by rw [LinearMap.mem_ker.mp e];exact J.zero_mem
  have a := Twv.balance (K ⊓ J.comap R) R
  rw [h,inf_assoc,q] at a
  have b := Twv.balance K R
  have c := Submodule.finrank_sup_add_finrank_inf_eq J (K.map R)
  exact (show ∀ u v w x y m n : ℕ, u+v=w → x+v=y → m+u=n+x → w+m=y+n by
    intros;omega) _ _ _ _ _ _ _ a b c

namespace Blind

theorem line (b : Blind r z K J) (n : z ≠ 0) : finrank ℂ J ≤ 1 := by
  by_contra! p
  exact Nat.not_lt_of_ge b.enough (physical_rows r.correct (by decide) n p b.kills)

theorem invisible (b : Blind r z K J) {i : Fin 40} {M : Mat4} (m : M ∈ K)
    (e : r.F.left i M ≠ 0) (j : V) (l : j ∈ J) : r.F.right i (vecMulVec z j) = 0 :=
  (mul_eq_zero.mp (show r.F.left i M * r.F.right i (vecMulVec z j) = 0 from
    congrFun (b.kills M m j l) i)).resolve_left e

theorem enlarge (b : Blind r z K J) {R : Mat4 →ₗ[ℂ] V} {w : Words 40}
    (p : Reads r z K R w) : Blind r z (K ⊓ J.comap R) (J ⊔ K.map R) := by
  refine ⟨b.enough.trans (subspace_count K J R).ge,?_⟩
  intro M k j l
  funext i
  rw [send_apply]
  by_cases n : r.F.left i M = 0
  · rw [n,zero_mul];rfl
  have e := p i M k.1 n
  have a := e M k.1
  rw [b.invisible k.1 n _ k.2] at a
  have y := (mul_eq_zero.mp a).resolve_left n
  obtain ⟨u,h,_,⟨N,m,rfl⟩,rfl⟩ := Submodule.mem_sup.mp l
  rw [vecMulVec_add,map_add,b.invisible k.1 n u h,← e _ m,y,mul_zero,zero_add,mul_zero]
  rfl

end Blind

end Rank41.Ten

#print axioms Rank41.Ten.Blind.enlarge
#print axioms Rank41.Ten.Blind.line
