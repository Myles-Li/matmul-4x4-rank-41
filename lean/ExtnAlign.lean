import ExtnPlanes

/-! # Alignment and affine ratios between matched pairs -/

noncomputable section
namespace Rank41.Extn
open Module Matrix Rank41.Incidence Radial Motion Pencil Filter
variable {n : ℕ} (r : Radial n)

variable {P L M : Pair}

theorem eval_det (P L : Pair) (q : Form) :
    q (determinant P L q) = 2 * (q (P e₁) * q (L e₂) - q (P e₂) * q (L e₁)) :=
  minor_eval _ _ _ _ _

theorem parallel (P L : Pair) (ip : Function.Injective P)
    (h : ∀ q : Form, q (P e₁) * q (L e₂) = q (P e₂) * q (L e₁)) :
    ∃ t : ℂ, L = t • P := by
  have u : P e₂ ∈ line (P e₁) ∨ L e₁ ∈ line (P e₁) :=
    factor_ann _ _ _ (fun q k => by
      rw [← h,show q (P e₁) = 0 from k (Submodule.mem_span_singleton_self _),zero_mul])
  have k : P e₂ ∉ line (P e₁) := by
    intro h
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp h
    rw [← map_smul] at hc
    exact zero_ne_one ((mul_zero c).symm.trans (show c * 0 = (1:ℂ) from congrArg Prod.snd (ip hc)))
  obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp (u.resolve_left k)
  have d : P e₁ ∈ (⊥ : Submodule ℂ T) ∨ L e₂ - t • P e₂ ∈ (⊥ : Submodule ℂ T) := by
    apply factor_ann
    intro q _
    rw [map_sub,map_smul,smul_eq_mul,mul_sub,h,← ht,map_smul,smul_eq_mul]
    ring
  have np : P e₁ ≠ 0 := fun e => one_ne_zero
    (show (1:ℂ) = 0 from congrArg Prod.fst (ip (e.trans (map_zero P).symm)))
  have p := sub_eq_zero.mp (show L e₂ - t • P e₂ = 0 from d.resolve_left np)
  refine ⟨t,LinearMap.ext fun x => ?_⟩
  rw [LinearMap.smul_apply,two_eval L x,two_eval P x,p,← ht,smul_add,smul_comm _ t,smul_comm x.2 t]

theorem combination (ip : Function.Injective P) (ne : determinant P M ≠ 0)
    (mem : determinant P M ∈ line (determinant P L)) :
    ∃ c h : ℂ, c ≠ 0 ∧ ∀ x, M x = c • (L x - h • P x) := by
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp mem
  have nc : c ≠ 0 := fun z => ne (by rw [← hc,z,zero_smul])
  have eq (q : Form) : q (P e₁) * q ((M - c • L) e₂) =
      q (P e₂) * q ((M - c • L) e₁) := by
    have t := congrArg q (LinearMap.congr_fun hc q)
    rw [LinearMap.smul_apply,map_smul,smul_eq_mul,eval_det,eval_det] at t
    simp only [LinearMap.sub_apply,LinearMap.smul_apply,map_sub,map_smul,smul_eq_mul]
    linear_combination - t / 2
  obtain ⟨t,ht⟩ := parallel P _ ip eq
  refine ⟨c,-t/c,nc,fun x => ?_⟩
  have p := LinearMap.congr_fun ht x
  rw [LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.smul_apply,sub_eq_iff_eq_add] at p
  rw [p,smul_sub,smul_smul,mul_div_cancel₀ _ nc,neg_smul,sub_neg_eq_add,add_comm]

variable {a : Fin n → Form} {u v : Words n}

theorem Match.align (m : Match a u v) (ip : Function.Injective P)
    (h : LinearMap.range m.P = LinearMap.range P) :
    ∃ w : Match a u v, w.P = P := by
  obtain ⟨j,hj⟩ := m.P.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr m.free.left)
  let S := j.comp P
  have e (x) : m.P (S x) = P x := by
    obtain ⟨y,hy⟩ := h.ge (show P x ∈ LinearMap.range P from ⟨_,rfl⟩)
    change m.P (j (P x)) = P x
    rw [← hy,show j (m.P y) = y from LinearMap.congr_fun hj y]
  have i : Function.Injective S := fun x y h => ip (by rw [← e x,← e y,h])
  refine ⟨⟨P,m.L.comp S,⟨ip,m.free.right.comp i,?_⟩,?_⟩,rfl⟩
  · intro c x hc
    apply i
    rw [map_zero]
    exact m.free.apart c _ (by rw [e]; exact hc)
  intro x
  exact (congrArg (diagonal a u) (e x).symm).trans (m.eq _)

end Rank41.Extn

#print axioms Rank41.Extn.combination
