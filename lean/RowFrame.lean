import CrossTangents

/-! # Row directions in dimension four
Choose three representatives modulo y avoiding one hyperplane.
Only elementary linear algebra is needed for the choice. -/

noncomputable section
namespace Rank41
open Module Matrix
variable {K : Type*} [Field K]

theorem detecting_form {x : V4 K} (hx : x ≠ 0) : ∃ f : V4 K →ₗ[K] K, f x ≠ 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  exact ⟨LinearMap.proj i,hi⟩

private def combine (y c u v : V4 K) : K × K × K × K →ₗ[K] V4 K where
  toFun z := z.1 • y + z.2.1 • c + z.2.2.1 • u + z.2.2.2 • v
  map_add' p q := by
    simp only [Prod.fst_add,Prod.snd_add,add_smul]
    abel
  map_smul' s p := by simp [smul_add,smul_smul]

private theorem span_four {y c u v : V4 K} {f g L : V4 K →ₗ[K] K}
    (fy : f y ≠ 0) (ly : L y = 0) (lc : L c ≠ 0)
    (fu : f u = 0) (lu : L u = 0) (gu : g u ≠ 0)
    (fv : f v = 0) (lv : L v = 0) (gv : g v = 0) (nv : v ≠ 0) :
    Function.Surjective (combine y c u v) := by
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by simp [finrank_prod,V4])).mp
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  rintro ⟨a,b,d,e⟩ h
  change a • y + b • c + d • u + e • v = 0 at h
  have hb := congrArg L h
  simp [ly,lc,lu,lv] at hb
  subst b
  have ha := congrArg f h
  simp [fu,fv,fy] at ha
  subst a
  have hd := congrArg g h
  simp [gu,gv] at hd
  subst d
  simp [nv] at h
  subst e
  rfl

def fourRows (y b d k : V4 K) : M4 K →ₗ[K] V4 K × V4 K × V4 K × V4 K :=
  (atRow y).prod ((atRow b).prod ((atRow d).prod (atRow k)))

/-- A convenient spanning property and all three pairwise surjections. -/
structure RowBasis (y b d k : V4 K) : Prop where
  bd : FreeRows y b d
  bk : FreeRows y b k
  dk : FreeRows y d k
  split : ∀ B : M4 K, vecMul y B = 0 →
    ∃ U V W : M4 K, U + V + W = B ∧
      (vecMul y U = 0 ∧ vecMul b U = 0 ∧ vecMul d U = 0) ∧
      (vecMul y V = 0 ∧ vecMul b V = 0 ∧ vecMul k V = 0) ∧
      (vecMul y W = 0 ∧ vecMul d W = 0 ∧ vecMul k W = 0)

theorem row_basis_of_inj (y b d k : V4 K) (inj : Function.Injective (fourRows y b d k)) :
    RowBasis y b d k := by
  have surj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by simp [M4,RectangularCompletion.Mat,V4,finrank_matrix,finrank_prod])).mp inj
  have lift (s t u : V4 K) :
      ∃ U : M4 K, vecMul y U = 0 ∧ vecMul b U = s ∧ vecMul d U = t ∧ vecMul k U = u := by
    obtain ⟨U,h⟩ := surj (0,s,t,u)
    change (vecMul y U,vecMul b U,vecMul d U,vecMul k U) = (0,s,t,u) at h
    exact ⟨U,by simpa only [Prod.mk.injEq] using h⟩
  constructor
  · intro s t
    obtain ⟨B,r,v,w,_⟩ := lift s t 0
    exact ⟨B,r,v,w⟩
  · intro s t
    obtain ⟨B,r,v,_,w⟩ := lift s 0 t
    exact ⟨B,r,v,w⟩
  · intro s t
    obtain ⟨B,r,_,v,w⟩ := lift 0 s t
    exact ⟨B,r,v,w⟩
  · intro B h
    obtain ⟨U,r₁,u₁,u₂,u₃⟩ := lift 0 0 (vecMul k B)
    obtain ⟨V,r₂,v₁,v₂,v₃⟩ := lift 0 (vecMul d B) 0
    obtain ⟨W,r₃,w₁,w₂,w₃⟩ := lift (vecMul b B) 0 0
    refine ⟨U,V,W,inj ?_,⟨r₁,u₁,u₂⟩,⟨r₂,v₁,v₃⟩,⟨r₃,w₂,w₃⟩⟩
    simp [fourRows,h,r₁,r₂,r₃,u₁,u₂,u₃,v₁,v₂,v₃,w₁,w₂,w₃,vecMul_add]

theorem choose_rows {y c : V4 K} (L : V4 K →ₗ[K] K) (hy : y ≠ 0)
    (ly : L y = 0) (lc : L c ≠ 0) :
    ∃ d k, RowBasis y c d k ∧ L d ≠ 0 ∧ L k ≠ 0 := by
  obtain ⟨f,fy⟩ := detecting_form hy
  obtain ⟨u,fu,lu,_,nu⟩ := common_zero_three f L 0
  obtain ⟨g,gu⟩ := detecting_form nu
  obtain ⟨v,fv,lv,gv,nv⟩ := common_zero_three f L g
  have all := span_four fy ly lc fu lu gu fv lv gv nv
  refine ⟨c+u,c+v,row_basis_of_inj _ _ _ _ ?_,by simpa [lu],by simpa [lv]⟩
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro B eq
  change (vecMul y B,vecMul c B,vecMul (c+u) B,vecMul (c+v) B) = (0,0,0,0) at eq
  simp only [Prod.mk.injEq] at eq
  obtain ⟨hy',hc,hu,hv⟩ := eq
  rw [add_vecMul,hc,zero_add] at hu hv
  by_contra hn
  obtain ⟨w,hw⟩ := detect_row hn
  obtain ⟨⟨a,b,d,e⟩,rfl⟩ := all w
  apply hw
  change vecMul (a • y + b • c + d • u + e • v) B = 0
  simp only [add_vecMul,smul_vecMul,hy',hc,hu,hv,smul_zero,add_zero]

end Rank41

#print axioms Rank41.choose_rows
