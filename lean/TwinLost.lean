import TwinSize

/-! # Linear forms lost by two simultaneous motions -/

noncomputable section
namespace Rank41.Radial
open Module Matrix Rank41.Incidence
variable {n : ℕ} (r : Radial n)


open Pencil

def Lost (q w : V) (f : r.G →ₗ[ℂ] ℂ) :=
  f ≠ 0 ∧ (∀ z, f (r.watchMove q z) = 0) ∧ ∀ z, f (r.watchMove w z) = 0

variable {q w : V}

theorem lost_of_small (h : finrank ℂ (LinearMap.range ((r.shadowQ q).comp (r.watchMove w))) +
    finrank ℂ (LinearMap.range (r.watchMove q)) < finrank ℂ r.G) :
    ∃ f, r.Lost q w f := by
  let R := LinearMap.range (r.watchMove q)
  let L := (r.shadowQ q).comp (r.watchMove w)
  have no : ¬Function.Surjective L := by
    intro e
    have g := R.finrank_quotient_add_finrank
    change finrank ℂ (LinearMap.range L) + finrank ℂ R < finrank ℂ r.G at h
    rw [LinearMap.range_eq_top.mpr e,finrank_top] at h
    exact h.ne g
  obtain ⟨v,nv⟩ := not_forall.mp no
  obtain ⟨f,hf,k⟩ := Submodule.exists_le_ker_of_notMem (show v ∉ LinearMap.range L from nv)
  obtain ⟨a,rfl⟩ := R.mkQ_surjective v
  refine ⟨f.comp R.mkQ,fun e => hf (LinearMap.congr_fun e a),?_,fun z => k ⟨z,rfl⟩⟩
  intro z
  rw [LinearMap.comp_apply,show R.mkQ (r.watchMove q z) = 0 from
    (Submodule.Quotient.mk_eq_zero _).mpr ⟨z,rfl⟩,map_zero]

theorem lost_exists (g : r.Strong) (a : r.RowNull q) (w : V)
    (size : 4 * finrank ℂ r.Q < 3 * finrank ℂ r.G) :
    ∃ f, r.Lost q w f := by
  apply r.lost_of_small
  have v := r.twin_size g a
  have u := r.shadow_size a w
  have t := (r.watchMove q).finrank_range_add_finrank_ker
  omega

theorem arbitrary_qrow {s : Radial n} (m : r.Mirror s) (u : V) :
    ∃ B : r.U, vecMul s.p B.val = u := by
  obtain ⟨f,hf⟩ := dot_form s.q
  have qf : s.p ⬝ᵥ f ≠ 0 := by rw [← hf]; exact s.pure.qp
  have yf : r.y ⬝ᵥ f = 0 := by rw [← hf,← m.sx]; exact s.pure.qx
  let v := (s.p ⬝ᵥ f)⁻¹ • u
  have hz : vecMul r.y (vecMulVec f v) = 0 := by rw [vecMul_vecMulVec,yf,zero_smul]
  exact ⟨⟨_,hz⟩,(vecMul_vecMulVec _ _ _).trans (smul_inv_smul₀ qf u)⟩

theorem lost_line {s : Radial n} (m : r.Mirror s) {t : ℂ}
    (a : r.score w = -t) (b : r.scoreN w = 1) {f} (h : r.Lost s.p w f) (u : V) :
    f (r.imageJ.mkQ (-t • u,u)) = 0 := by
  obtain ⟨B,hB⟩ := r.arbitrary_qrow m u
  have eq := congrArg f (r.watch_alternating w s.p B)
  rw [map_sub,h.2.2,h.2.1,sub_zero,m.scores.1,m.scores.2,a,b,hB,one_smul,zero_smul] at eq
  change 0 = f (r.imageJ.mkQ ((-t • u,u) - 0)) at eq
  rw [sub_zero] at eq
  exact eq.symm

theorem lost_dot {s : Radial n} (m : r.Mirror s) {t : ℂ}
    (a : r.score w = -t) (b : r.scoreN w = 1) {f} (h : r.Lost s.p w f) :
    ∃ v : V, v ≠ 0 ∧ ∀ u z : V, f (r.imageJ.mkQ (u,z)) = (u + t • z) ⬝ᵥ v := by
  let d := (f.comp r.imageJ.mkQ).comp (LinearMap.inl ℂ V V)
  obtain ⟨v,hv⟩ := dot_form d
  have e (u z : V) : f (r.imageJ.mkQ (u,z)) = (u + t • z) ⬝ᵥ v := by
    have eq : (u,z) = (u + t • z,(0 : V)) + (-t • z,z) :=
      Prod.ext (by simp) (by simp)
    rw [eq,map_add,map_add,r.lost_line m a b h,add_zero]
    exact hv _
  refine ⟨v,?_,e⟩
  intro k
  apply h.1
  apply LinearMap.ext
  intro g
  obtain ⟨⟨u,z⟩,rfl⟩ := r.imageJ.mkQ_surjective g
  rw [e,k,dotProduct_zero,LinearMap.zero_apply]

end Rank41.Radial

#print axioms Rank41.Radial.lost_exists
#print axioms Rank41.Radial.lost_dot
