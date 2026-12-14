import VerticalBlind

/-! # A detected row determines all other readings -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r} {d : Chart t}
open CoefficientRankSum RectangularCompletion


variable {K : Submodule ℂ Mat4} {R S : Mat4 →ₗ[ℂ] V} {w u : Words 40} {z : V}

namespace Blind

theorem first (h : 10 ≤ finrank ℂ K) (p : Reads r z K R w) :
    Blind r z (K ⊓ LinearMap.ker R) (K.map R) := by
  have l : Blind r z K ⊥ := by
    refine ⟨h.trans (Nat.le_add_right _ _),?_⟩
    intro M _ j t
    rw [show j = 0 from t,vecMulVec_zero,map_zero]
  simpa using l.enlarge p

theorem extends_line {J : Submodule ℂ V} (b : Blind r z K J) (p : Reads r z K R w)
    (n : z ≠ 0) {j : V} (m : j ∈ J) (e : j ≠ 0) : K.map R ≤ J := by
  have h := (b.enlarge p).line n
  exact le_sup_right.trans (Seven.line_comparison h (Submodule.mem_sup_left m) e m)

theorem shared_line (h : 10 ≤ finrank ℂ K) (p : Reads r z K R w)
    (q : Reads r z K S u) (n : z ≠ 0) {M : Mat4} (m : M ∈ K) (e : R M ≠ 0)
    {i : Fin 40} (a : r.F.left i M ≠ 0) (f : r.F.right i (vecMulVec z (R M)) ≠ 0) :
    K ⊓ LinearMap.ker R ≤ LinearMap.ker S ∧ K.map S ≤ K.map R := by
  let L := K ⊓ LinearMap.ker R
  let J := K.map R
  have j : R M ∈ J := ⟨M,m,rfl⟩
  have b := first h p
  have l : L.map S ≤ J := b.extends_line (w := u)
    (fun k _ r t _ v => q k _ r.1 t _ v.1) n j e
  have h₀ : w i ≠ 0 := by
    rw [← p i M m a M m] at f
    exact right_ne_zero_of_mul f
  have k : L ≤ LinearMap.ker S := by
    intro N hn
    have v := p i M m a N hn.1
    rw [LinearMap.mem_ker.mp hn.2,vecMulVec_zero,map_zero] at v
    have y := q i M m a N hn.1
    rw [(mul_eq_zero.mp v).resolve_right h₀,zero_mul] at y
    by_contra bad
    have x : S N ∈ J := l ⟨N,hn,rfl⟩
    have g : J ≤ LinearMap.ker ((r.F.right i).comp (rowOuter z)) :=
      Seven.line_comparison (b.line n) x bad y.symm
    exact f (g j)
  refine ⟨k,?_⟩
  have t : Blind r z L (J ⊔ K.map S) := by
    refine ⟨b.enough.trans (Nat.add_le_add_left (Submodule.finrank_mono le_sup_left) _),?_⟩
    intro N hn y v
    obtain ⟨x,g,_,⟨P,o,rfl⟩,rfl⟩ := Submodule.mem_sup.mp v
    rw [vecMulVec_add,map_add,b.kills N hn _ g,zero_add]
    funext j
    rw [send_apply]
    by_cases d : r.F.left j N = 0
    · rw [d,zero_mul];rfl
    have c := q j N hn.1 d N hn.1
    rw [LinearMap.mem_ker.mp (k hn),vecMulVec_zero,map_zero] at c
    rw [← q j N hn.1 d P o,(mul_eq_zero.mp c).resolve_left d,mul_zero,mul_zero];rfl
  exact le_sup_right.trans (Seven.line_comparison (t.line n) (Submodule.mem_sup_left j) e j)

end Blind

end Rank41.Ten

#print axioms Rank41.Ten.Blind.extends_line
#print axioms Rank41.Ten.Blind.shared_line
