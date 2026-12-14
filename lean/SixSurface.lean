import ColumnBound
import MobileWords
import BlindAll

/-! # The physical kernel at six dimensions -/

noncomputable section
namespace Rank41.Radial
open Module Matrix Rank41.Incidence
variable {n : ℕ} (r : Radial n)


variable {z w : perp r.y} {u v : V}

theorem allowed_iff (M : Mat4) :
    M ∈ r.allowed z ↔ M *ᵥ z.val = 0 ∧ Respects r.F r.X M := by
  constructor
  · intro h
    exact ⟨kill_z ⟨M,h⟩,loses ⟨M,h⟩⟩
  rintro ⟨a,h⟩
  exact LinearMap.mem_ker.mpr (Prod.ext a (funext fun i => h i (r.silent _ i.property)))

theorem allowed_large (g : r.Covered) (z : perp r.y) :
    10 ≤ finrank ℂ (r.allowed z) := by
  let T := (atCol z.val).prod (r.A.prod r.N)
  have e : LinearMap.ker T ≤ r.allowed z := by
    intro M m
    have p : T M = 0 := m
    exact (r.allowed_iff _).mpr ⟨congrArg Prod.fst p,
      g _ (congrArg Prod.fst (congrArg Prod.snd p)) (congrArg Prod.snd (congrArg Prod.snd p))⟩
  have t := T.finrank_range_add_finrank_ker
  have u := Submodule.finrank_le (LinearMap.range T)
  rw [finrank_prod,finrank_prod,finrank_self,dimV] at u
  rw [dimM] at t
  exact le_trans (by omega) (Submodule.finrank_mono e)

theorem graph_size (g : r.Covered) (al : r.Aligned z u v) :
    22 ≤ finrank ℂ r.simult + finrank ℂ (r.Γ z u) := by
  have lo : LinearMap.range (r.compareWords z u) ≤ LinearMap.ker r.shift := by
    rintro _ ⟨⟨M,B⟩,rfl⟩
    change r.shift (r.feed z u M + -r.xWord B) = 0
    rw [map_add,map_neg]
    change r.decode r.P (send r.F M.val (vecMulVec z.val u)) +
      -r.decode r.P (send r.F r.X B) = 0
    rw [r.exchange_pair al M.val (loses M),kill_outer M,
      decode_x _ _ (r.g.pure_respects r.pure),vecMulVec_mul,
      show vecMul r.y B.val = 0 from B.property,vecMulVec_zero,neg_zero,add_zero]
  have a := Submodule.finrank_mono lo
  have b := r.shift.finrank_range_add_finrank_ker
  have c := (r.compareWords z u).finrank_range_add_finrank_ker
  rw [finrank_prod,r.dimU] at c
  have d := r.dimS
  have e := r.allowed_large g z
  have k := r.dim_simult
  unfold J at k
  unfold Γ
  omega

theorem graph_large (g : r.Covered) (small : finrank ℂ r.simult ≤ 16)
    (al : r.Aligned z u v) : 6 ≤ finrank ℂ (r.Γ z u) := by
  have a := r.graph_size g al
  omega

theorem second_kernel {T : Type} [AddCommGroup T] [Module ℂ T] [FiniteDimensional ℂ T]
    (m d : T →ₗ[ℂ] Mat4) (inj : Function.Injective m)
    (res : ∀ x, Respects r.F r.X (m x)) (nz : z ≠ 0)
    (kills : ∀ x, m x *ᵥ z.val = 0) (im : ∀ x, vecMul r.y (d x) = 0)
    (e : ∀ x y, m x * d y = m y * d x) (mono : ∀ x, d x = 0 → m x = 0)
    (big : 6 ≤ finrank ℂ T) :
    ∃ w : perp r.y, w ∉ Submodule.span ℂ {z} ∧ ∀ a, m a *ᵥ w.val = 0 := by
  by_contra! no
  have h := r.first_bound m inj res
  have ex := exchange_control m d r.g.toFrame.right_ne nz kills im e
    (by omega) (Or.inr (fun w k => by_contradiction fun n => by
      obtain ⟨a,ha⟩ := no w n
      exact ha (k a)))
  have p := rk_mono (a := d) (b := m) mono
  rw [rk,LinearMap.finrank_range_of_inj inj] at p
  omega

theorem extra_killed (g : r.Covered) (small : finrank ℂ r.simult ≤ 16)
    (al : r.Aligned z u v) (nz : z ≠ 0) (nu : u ≠ 0) (see : Pencil.Sees r.F z.val) :
    ∃ w : perp r.y, w ∉ Submodule.span ℂ {z} ∧ ∀ a, r.firstOf z u a *ᵥ w.val = 0 := by
  let U := LinearMap.range (r.firstOf z u)
  have dim : finrank ℂ U = finrank ℂ (r.Γ z u) := LinearMap.finrank_range_of_inj (r.first_inj z u)
  obtain ⟨L,hL⟩ := (send r.F r.X).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr r.xinj)
  let H := L.comp (pack r.F (vecMulVec z.val u))
  have act (x : r.Γ z u) : H (r.firstOf z u x) = r.secondOf z u x := by
    change L (send r.F (r.firstOf z u x) (vecMulVec z.val u)) = _
    rw [r.word_eq]
    exact LinearMap.congr_fun hL _
  have k : ∃ w : perp r.y, w ∉ Submodule.span ℂ {z} ∧ ∀ M : U, M.val *ᵥ w.val = 0 := by
    apply r.second_kernel U.subtype (H.domRestrict U) U.subtype_injective _ nz
    · rintro ⟨_,x,rfl⟩
      exact kill_z x.val.1
    · rintro ⟨_,x,rfl⟩
      change vecMul r.y (H (r.firstOf z u x)) = 0
      rw [act]
      exact x.val.2.property
    · rintro ⟨_,x,rfl⟩ ⟨_,y,rfl⟩
      change r.firstOf z u x * H (r.firstOf z u y) =
        r.firstOf z u y * H (r.firstOf z u x)
      rw [act,act,r.crosses]
    · rintro ⟨_,x,rfl⟩ hx
      have b := r.graph_unseen z u x ((act x).symm.trans hx)
      rwa [Submodule.finrank_eq_zero.mp (see _ nu),Submodule.mem_bot] at b
    · rw [dim]; exact r.graph_large g small al
    · rintro ⟨_,x,rfl⟩
      exact loses x.val.1
  obtain ⟨w,nw,m⟩ := k
  exact ⟨w,nw,fun a => m ⟨_,a,rfl⟩⟩

def flat (z w : perp r.y) := r.allowed z ⊓ LinearMap.ker (atCol w.val)

theorem flat_dim (nz : z ≠ 0) (nw : w ∉ Submodule.span ℂ {z}) :
    finrank ℂ (r.flat z w) ≤ 6 := by
  let S := Submodule.span ℂ {z}
  let D := S ⊔ Submodule.span ℂ {w}
  have high : S < D := lt_of_le_of_ne le_sup_left (fun e =>
    nw ((sup_eq_left.mp e.symm) (Submodule.mem_span_singleton_self w)))
  have h := Submodule.finrank_lt_finrank_of_lt high
  rw [show finrank ℂ S = 1 from finrank_span_singleton nz] at h
  let L := (restrictY r.y).comp (r.flat z w).subtype
  have kill (x : r.flat z w) : D ≤ LinearMap.ker (L x) :=
    sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr
      (kill_z (r := r) (z := z) ⟨x.val,x.property.1⟩))
      ((Submodule.span_singleton_le_iff_mem _ _).mpr x.property.2)
  have c := rk_vanish L D kill
  rw [perp_dim r.g.toFrame.right_ne,dimV] at c
  have a := r.first_bound (r.flat z w).subtype (Submodule.subtype_injective _)
    (fun x => loses (r := r) (z := z) ⟨x.val,x.property.1⟩)
  change finrank ℂ (r.flat z w) ≤ rk L + 2 at a
  omega


theorem kernel_plane (g : r.Covered) (small : finrank ℂ r.simult ≤ 16)
    (al : r.Aligned z u v) (nz : z ≠ 0) (nu : u ≠ 0) (see : Pencil.Sees r.F z.val) :
    ∃ w : perp r.y, w ∉ Submodule.span ℂ {z} ∧
      ∀ M ∈ r.allowed z, send r.F M (vecMulVec z.val u) ∈ r.realWords ↔ M *ᵥ w.val = 0 := by
  obtain ⟨w,nw,h⟩ := r.extra_killed g small al nz nu see
  have l : LinearMap.range (r.firstOf z u) ≤ r.flat z w := by
    rintro _ ⟨a,rfl⟩
    exact ⟨a.val.1.property,h a⟩
  have eq := Submodule.eq_of_le_of_finrank_le l (by
    rw [LinearMap.finrank_range_of_inj (r.first_inj z u)]
    exact (r.flat_dim nz nw).trans (r.graph_large g small al))
  refine ⟨w,nw,fun M hM => ⟨?_,?_⟩⟩
  · rintro ⟨B,hB,e⟩
    have k : ((⟨M,hM⟩,⟨B,hB⟩) : r.allowed z × r.U) ∈ r.Γ z u := by
      change r.feed z u ⟨M,hM⟩ + -r.xWord ⟨B,hB⟩ = 0
      rw [← sub_eq_add_neg,sub_eq_zero]
      exact Subtype.ext e.symm
    exact h ⟨_,k⟩
  intro t
  obtain ⟨a,rfl⟩ := eq.ge (show M ∈ r.flat z w from ⟨hM,t⟩)
  exact ⟨_,a.val.2.property,(r.word_eq z u a).symm⟩

end Rank41.Radial

#print axioms Rank41.Radial.extra_killed
#print axioms Rank41.Radial.flat_dim
