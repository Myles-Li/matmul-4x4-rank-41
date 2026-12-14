import PolesPosition

/-! # Two complementary coordinates on a three-dimensional row space -/

noncomputable section
namespace Rank41.Poles
open Module Matrix Rank41.Incidence Radial Motion Extn
variable {n : ℕ} {r : Radial n}


abbrev TwoRows := V × V
abbrev TwoCols := Fin 2 → ℂ
abbrev rowBasis : Basis (Fin 6 ⊕ Fin 2) ℂ TwoRows :=
  basisFor _ _ (by simp [TwoRows,finrank_prod])

def project (v : V) : TwoRows →ₗ[ℂ] TwoCols := LinearMap.pi fun i =>
  (dotLeft v).comp (if i = 0 then LinearMap.fst ℂ V V else LinearMap.snd ℂ V V)

def appendPair (x : V) (i : Fin 2) : TwoRows := if i = 0 then (x,0) else (0,x)

theorem pair_eval (v x : V) : project v ∘ appendPair x =
    fun i => (v ⬝ᵥ x) • (Pi.basisFun ℂ (Fin 2) i) := by
  funext i j
  fin_cases i <;> fin_cases j <;> simp [project,appendPair,dotLeft]

theorem pair_volume (v x : V) :
    (Pi.basisFun ℂ (Fin 2)).det (project v ∘ appendPair x) = (v ⬝ᵥ x)^2 := by
  rw [pair_eval,AlternatingMap.map_smul_univ,Basis.det_self]
  simp

def extended (u : Fin 6 → TwoRows) (x : V) :=
  rowBasis.det (Sum.elim u (appendPair x))

theorem pair_scale {u : Fin 6 → TwoRows} {v : V}
    (ind : LinearIndependent ℂ u) (kill : ∀ i, project v (u i) = 0) :
    ∃ a : ℂ, ∀ x, a * extended u x = (v ⬝ᵥ x)^2 := by
  obtain ⟨a,h⟩ := complementary rowBasis (Pi.basisFun ℂ (Fin 2)) ind (project v) kill
  exact ⟨a,fun x => (h (appendPair x)).trans (pair_volume v x)⟩

theorem project_zero {M : Mat4} {v : V} (k : M *ᵥ v = 0) (c d : V) :
    project v (rowsAt c d M) = 0 := by
  have a (x : V) : v ⬝ᵥ vecMul x M = 0 := by
    rw [dotProduct_comm,← dotProduct_mulVec,k,dotProduct_zero]
  funext i
  by_cases h : i = 0
  · rw [project,LinearMap.pi_apply,if_pos h]; exact a c
  rw [project,LinearMap.pi_apply,if_neg h]; exact a d

def scaleSecond (t : ℂ) : TwoRows →ₗ[ℂ] TwoRows :=
  (LinearMap.fst ℂ V V).prod (t • LinearMap.snd ℂ V V)

theorem scaleSecond_det (t : ℂ) : LinearMap.det (scaleSecond t) = t^4 := by
  let b := (Pi.basisFun ℂ (Fin 4)).prod (Pi.basisFun ℂ (Fin 4))
  let w : Fin 4 ⊕ Fin 4 → ℂ := Sum.elim (fun _ => 1) (fun _ => t)
  have e : scaleSecond t ∘ b = fun i => w i • b i := by
    funext i
    cases i <;> simp [b,w,scaleSecond]
  have k := b.det_comp (scaleSecond t) b
  rw [e,AlternatingMap.map_smul_univ,b.det_self,mul_one,smul_eq_mul,mul_one] at k
  rw [← k,Fintype.prod_sum_type]
  simp [w]

end Rank41.Poles

#print axioms Rank41.Poles.pair_scale
#print axioms Rank41.Poles.scaleSecond_det

