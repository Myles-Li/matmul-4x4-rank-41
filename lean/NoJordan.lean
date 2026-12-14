import ChainErrors

/-! # The diagonal action has no nontrivial Jordan chain -/

noncomputable section
namespace Rank41.Radial
open Module Matrix Rank41.Incidence
variable {n : ℕ} (r : Radial n)


open Pencil
variable {K : End ℂ V} {z v : V} {c : ℂ}

theorem active_targets (nz : z ≠ 0) (D : Submodule ℂ V)
    (m : ∀ i ∉ r.I, r.F.output i *ᵥ z ∈ D) : D = ⊤ := by
  obtain ⟨w,hw⟩ := normalized_dot nz
  apply top_unique
  intro u _
  obtain ⟨t,e,a⟩ := r.fills (vecMulVec u w)
  have h : atCol z (out r.F t) ∈ D := by
    change atCol z (∑ i, t i • r.F.output i) ∈ D
    rw [map_sum]
    apply D.sum_mem
    intro i _
    rw [map_smul]
    by_cases b : i ∈ r.I
    · rw [a i b,zero_smul]; exact D.zero_mem
    exact D.smul_mem _ (m i b)
  rwa [e,atCol_apply,outer_apply,dotProduct_comm,hw,one_smul] at h

theorem chain_overlap (full : r.H = ⊤) (k : r.RowAction K) (nz : z ≠ 0)
    (a : K z = c • z) (e : K v - c • v = z) :
    1 ≤ finrank ℂ (LinearMap.range (r.onTest z) ⊓
      LinearMap.range ((r.onTest v).domRestrict (LinearMap.ker (r.onTest z))) : Submodule ℂ V) := by
  have m : v ∉ ray z := by
    intro p
    obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp p
    rw [map_smul,a,smul_comm,sub_self] at e
    exact nz e.symm
  obtain ⟨d,f,w⟩ := tests nz m
  obtain ⟨u,hu⟩ := (r.H_mem d).mp (by rw [full]; trivial)
  obtain ⟨s,hs⟩ := (r.H_mem f).mp (by rw [full]; trivial)

  let i : r.E := ⟨(d,u),hu⟩
  let j : r.E := ⟨(f,s),hs⟩
  have p : r.onTest z (r.edges i) = r.theta c := by
    rw [r.root_test k a,show r.onRow z i = 1 from (dotProduct_comm z d).trans w.ad,one_smul]
  have q : r.onTest z (r.edges j) = 0 := by
    rw [r.root_test k a,show r.onRow z j = 0 from (dotProduct_comm z f).trans w.ae,zero_smul]
  have l : r.onTest v (r.edges j) = r.theta c := by
    rw [r.test_edge k,sub_eq_iff_eq_add.mp e]
    change (v ⬝ᵥ f) • r.p - ((z + c • v) ⬝ᵥ f) • r.x = _
    rw [add_dotProduct,smul_dotProduct,dotProduct_comm v f,dotProduct_comm z f,w.ae,w.ne,
      smul_eq_mul,mul_one,zero_add,one_smul]
    rfl
  let S := LinearMap.range (r.onTest z) ⊓
    LinearMap.range ((r.onTest v).domRestrict (LinearMap.ker (r.onTest z)))
  have t : r.theta c ∈ S := ⟨⟨_,p⟩,⟨⟨_,q⟩,l⟩⟩
  have d := Submodule.finrank_mono ((Submodule.span_singleton_le_iff_mem _ _).mpr t)
  rwa [finrank_span_singleton (show r.theta c ≠ 0 from sub_ne_zero.mpr
    (r.pure.independent c))] at d

theorem rank_pair {X : Type} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    (A B : X →ₗ[ℂ] V) :
    rk (A.prod B) = rk A + rk (B.domRestrict (LinearMap.ker A)) := by
  let L := B.domRestrict (LinearMap.ker A)
  have e : (LinearMap.ker L).map (LinearMap.ker A).subtype = LinearMap.ker (A.prod B) := by
    ext x
    constructor
    · rintro ⟨u,h,rfl⟩; exact Prod.ext (show A u.val = 0 from u.property) (show B u.val = 0 from h)
    intro h
    have m : A.prod B x = 0 := h
    exact ⟨⟨x,congrArg Prod.fst m⟩,congrArg Prod.snd m,rfl⟩
  have t := (A.prod B).finrank_range_add_finrank_ker
  rw [← e,Submodule.finrank_map_subtype_eq] at t
  have q := A.finrank_range_add_finrank_ker
  have w := L.finrank_range_add_finrank_ker
  exact (show ∀ a b c d e f : ℕ, a+b=c → d+e=c → f+b=e → a=d+f by intros; omega)
    _ _ _ _ _ _ t q w

theorem no_chain (g : r.Covered) (full : r.H = ⊤) (k : r.RowAction K)
    (small : finrank ℂ r.J ≤ finrank ℂ r.E + 2)
    (nz : z ≠ 0) (a : K z = c • z) (e : K v - c • v = z) : False := by
  let A := r.onTest z
  let B := (r.onTest v).domRestrict (LinearMap.ker A)
  have top : LinearMap.range A ⊔ LinearMap.range B = ⊤ := by
    apply r.active_targets nz
    intro i hi
    obtain ⟨M,m,u⟩ := r.action_error g full k hi
    have x := u z
    rw [a,mulVec_smul,← sub_smul] at x
    by_cases h : r.ratio i = c
    · rw [h,sub_self,zero_smul] at x
      have t := u v
      rw [sub_eq_iff_eq_add.mp e,mulVec_add,mulVec_smul,h,← sub_sub,
        sub_right_comm,sub_self,zero_sub] at t
      apply Submodule.mem_sup_right
      exact neg_mem_iff.mp (show -(r.F.output i *ᵥ z) ∈ LinearMap.range B from
        ⟨⟨⟨M,m⟩,x⟩,t⟩)
    apply Submodule.mem_sup_left
    exact ((LinearMap.range A).smul_mem_iff (sub_ne_zero.mpr h)).mp ⟨⟨M,m⟩,x⟩
  have d := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range A) (LinearMap.range B)
  rw [top,finrank_top,dimV] at d
  have j := r.chain_overlap full k nz a e
  have t := r.chain_limit k a e
  rw [rank_pair] at t
  exact (show ∀ a b c d e : ℕ, 4+a=b+c → 1≤a → b+c+d≤e+2 → e≤d+2 → False by
    intros; omega) _ _ _ _ _ d j t small

end Rank41.Radial

#print axioms Rank41.Radial.no_chain
