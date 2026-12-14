import SixSurface

/-! # All-or-nothing rank at a fully detected column -/

noncomputable section
namespace Rank41.Radial
open Module Matrix Rank41.Incidence
variable {n : ℕ} (r : Radial n)


def slots (z : perp r.y) : Submodule ℂ V where
  carrier := {u | ∃ v, r.Aligned z u v}
  zero_mem' := ⟨0,by simp [Aligned]⟩
  add_mem' := by
    rintro x y ⟨a,ha⟩ ⟨b,hb⟩
    refine ⟨a+b,?_⟩
    rw [Aligned,vecMulVec_add,vecMulVec_add,map_add,map_add,ha,hb]
  smul_mem' := by
    rintro t x ⟨a,ha⟩
    refine ⟨t • a,?_⟩
    rw [Aligned,vecMulVec_smul,vecMulVec_smul,map_smul,map_smul,ha]

variable {z : perp r.y} {b : V}

theorem slotmem {x : V} : x ∈ r.slots z ↔ ∃ v, r.Aligned z x v := Iff.rfl

def classMap := r.realWords.mkQ.domRestrict r.simult
abbrev extra := LinearMap.range r.classMap

theorem dim_extra : 12 + finrank ℂ r.extra = finrank ℂ r.simult := by
  have eq : (LinearMap.ker r.classMap).map r.simult.subtype = r.realWords := by
    ext w
    constructor
    · rintro ⟨v,h,rfl⟩
      exact (Submodule.Quotient.mk_eq_zero _).mp h
    intro h
    exact ⟨⟨w,r.real_sub h⟩,(Submodule.Quotient.mk_eq_zero _).mpr h,rfl⟩
  have k := r.classMap.finrank_range_add_finrank_ker
  have h := r.dim_real
  rw [← eq,Submodule.finrank_map_subtype_eq] at h
  rw [← h,add_comm]
  exact k

theorem surface_at (b a : V) (z : perp r.y) : r.surface b a *ᵥ z.val = (b ⬝ᵥ z.val) • a := by
  rw [surface_apply,adjust_eq,sub_mulVec,sub_mulVec,smul_mulVec,smul_mulVec,outer_apply,
    outer_apply,outer_apply,show r.y ⬝ᵥ z.val = 0 from z.property]
  simp

theorem slot_feeds (g : r.Covered) (bz : b ⬝ᵥ z.val = 0) (u : r.slots z) (a : V) :
    send r.F (r.surface b a) (vecMulVec z.val u.val) ∈ r.simult := by
  let M : r.allowed z := ⟨r.surface b a,(r.allowed_iff _).mpr
    ⟨by rw [surface_at,bz,zero_smul],r.surface_off g _ _⟩⟩
  obtain ⟨v,h⟩ := r.slotmem.mp u.property
  refine ⟨feed_mem M u.val,?_⟩
  change r.decode r.P (send r.F M.val (vecMulVec z.val u.val)) = 0
  rw [r.exchange_pair h _ (loses M),kill_outer M]

def spoke (g : r.Covered) (bz : b ⬝ᵥ z.val = 0) : r.slots z →ₗ[ℂ] V →ₗ[ℂ] r.extra where
  toFun u := ((r.realWords.mkQ.comp ((pack r.F (vecMulVec z.val u.val)).comp
    (r.surface b)))).codRestrict r.extra fun a => ⟨⟨_,r.slot_feeds g bz u a⟩,rfl⟩
  map_add' u v := by
    apply LinearMap.ext
    intro a
    apply Subtype.ext
    change r.realWords.mkQ (send r.F (r.surface b a) (vecMulVec z.val (u.val+v.val))) =
      r.realWords.mkQ (send r.F (r.surface b a) (vecMulVec z.val u.val)) +
      r.realWords.mkQ (send r.F (r.surface b a) (vecMulVec z.val v.val))
    rw [vecMulVec_add,map_add,map_add]
  map_smul' c u := by
    apply LinearMap.ext
    intro a
    apply Subtype.ext
    change r.realWords.mkQ (send r.F (r.surface b a) (vecMulVec z.val (c • u.val))) =
      c • r.realWords.mkQ (send r.F (r.surface b a) (vecMulVec z.val u.val))
    rw [vecMulVec_smul,map_smul,map_smul]

theorem spoke_iff (g : r.Covered) (bz : b ⬝ᵥ z.val = 0) (u : r.slots z) (a : V) :
    r.spoke g bz u a = 0 ↔ send r.F (r.surface b a) (vecMulVec z.val u.val) ∈ r.realWords :=
  Subtype.ext_iff.trans (Submodule.Quotient.mk_eq_zero _)

theorem spoke_kernel (g : r.Covered) (small : finrank ℂ r.simult ≤ 16)
    (nz : z ≠ 0) (see : Pencil.Sees r.F z.val) (u : r.slots z) (nu : u ≠ 0) :
    ∃ w : perp r.y, w ∉ Submodule.span ℂ {z} ∧
      ∀ b : V, ∀ bz : b ⬝ᵥ z.val = 0, ∀ a : V, r.spoke g bz u a = 0 ↔ (b ⬝ᵥ w.val) • a = 0 := by
  obtain ⟨v,al⟩ := r.slotmem.mp u.property
  obtain ⟨w,nw,h⟩ := r.kernel_plane g small al nz (fun e => nu (Subtype.ext e)) see
  refine ⟨w,nw,fun c cz a => ?_⟩
  rw [spoke_iff,h _ ((r.allowed_iff _).mpr ⟨by rw [surface_at,cz,zero_smul],
    r.surface_off g _ _⟩),surface_at]

theorem spoke_inj (g : r.Covered) (small : finrank ℂ r.simult ≤ 16)
    (nz : z ≠ 0) (see : Pencil.Sees r.F z.val)
    (bz : b ⬝ᵥ z.val = 0) (u : r.slots z) (ne : r.spoke g bz u ≠ 0) :
    Function.Injective (r.spoke g bz u) := by
  obtain ⟨w,_,h⟩ := r.spoke_kernel g small nz see u (fun e => ne (e ▸ map_zero _))
  have bw : b ⬝ᵥ w.val ≠ 0 := by
    intro e
    apply ne
    apply LinearMap.ext
    intro a
    exact (h b bz a).mpr (by rw [e,zero_smul])
  exact (injective_iff_map_eq_zero _).mpr fun a ha =>
    (smul_eq_zero.mp ((h b bz a).mp ha)).resolve_left bw

end Rank41.Radial

#print axioms Rank41.Radial.dim_extra
#print axioms Rank41.Radial.spoke_kernel
#print axioms Rank41.Radial.spoke_inj
