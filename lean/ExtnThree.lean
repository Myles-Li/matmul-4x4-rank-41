import ExtnTilt

/-! # A fixed nonzero form cannot vanish on three distinct radial planes -/

noncomputable section
namespace Rank41.Extn
open Module Matrix Rank41.Incidence Radial Motion Pencil Filter
variable {n : ℕ} (r : Radial n)

variable {r} {b : V}

theorem Four.three (h : Four r b) (a : FreeRow r.y b) {l : Form}
    {s t u : ℂ} (st : s ≠ t) (tu : t ≠ u) (su : s ≠ u)
    (p : LinearMap.ker (tilt r b s) ≤ LinearMap.ker l)
    (q : LinearMap.ker (tilt r b t) ≤ LinearMap.ker l)
    (f : LinearMap.ker (tilt r b u) ≤ LinearMap.ker l) : l = 0 := by
  let D := fun c => LinearMap.ker (tilt r b c)
  let L := (D s).subtype.coprod ((D t).subtype.coprod (D u).subtype)
  have i : Function.Injective L := by
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨x,y,z⟩ e
    change x.val + (y.val + z.val) = 0 at e
    rw [← add_assoc] at e
    have m : tilt r b u (x.val + y.val) = 0 := by
      rw [eq_neg_of_add_eq_zero_left e,map_neg,show tilt r b u z.val = 0 from z.property,neg_zero]
    obtain ⟨x0,y0⟩ := h.direct a st tu su x.property y.property m
    rw [x0,y0,zero_add,zero_add] at e
    exact Prod.ext (Subtype.ext x0) (Prod.ext (Subtype.ext y0) (Subtype.ext e))
  have d (v) : 2 ≤ finrank ℂ (D v) := by
    have j := (tilt r b v).finrank_range_add_finrank_ker
    have k := Submodule.finrank_le (LinearMap.range (tilt r b v))
    rw [dimV] at k
    rw [dimT] at j
    unfold D
    omega
  have full : LinearMap.range L = ⊤ := by
    apply Submodule.eq_of_le_of_finrank_le le_top
    rw [LinearMap.finrank_range_of_inj i,finrank_prod,finrank_prod,finrank_top,dimT]
    exact Nat.add_le_add (d s) (Nat.add_le_add (d t) (d u))
  have k : LinearMap.range L ≤ LinearMap.ker l := by
    rintro _ ⟨⟨x,y,z⟩,rfl⟩
    exact (LinearMap.ker l).add_mem (p x.property) ((LinearMap.ker l).add_mem (q y.property)
      (f z.property))
  exact LinearMap.ker_eq_top.mp (top_unique (full.ge.trans k))

def Follows (t : ℂ) (v : Witness r b) :=
  LinearMap.ker (tilt r b t) ≤ LinearMap.ker v.s.l

theorem Four.avoids (h : Four r b) (a : Good r b) (D : Submodule ℂ Form) :
    ∀ᶠ t : ℂ in cofinite, ∀ v : Witness r b, Follows t v → v.rayOf ≠ D := by
  by_contra bad
  have freq : ∃ᶠ t : ℂ in cofinite, ∃ v : Witness r b, Follows t v ∧ v.rayOf = D := by
    intro e
    exact bad (e.mono fun _ ht v f eq => ht ⟨v,f,eq⟩)
  obtain ⟨s,v,hv,ev⟩ := freq.exists
  obtain ⟨t,⟨w,hw,ew⟩,st⟩ := (freq.and_eventually (eventually_cofinite_ne s)).exists
  obtain ⟨u,⟨z,hz,ez⟩,su,tu⟩ := (freq.and_eventually
    ((eventually_cofinite_ne s).and (eventually_cofinite_ne t))).exists
  have fol {t} (m : Witness r b) (f : Follows t m) (e : m.rayOf = D) :
      LinearMap.ker (tilt r b t) ≤ LinearMap.ker v.s.l := by
    have p : v.s.l ∈ line m.s.l := (e.trans ev.symm).ge (Submodule.mem_span_singleton_self _)
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp p
    intro x hx
    rw [LinearMap.mem_ker,← hc,LinearMap.smul_apply,show m.s.l x = 0 from f hx,smul_zero]
  have e := h.three a.normal.1 st.symm tu.symm su.symm hv (fol w hw ew) (fol z hz ez)
  exact zero_ne_one (show (0:ℂ) = 1 by simpa only [e,LinearMap.zero_apply] using v.s.unit)

end Rank41.Extn

#print axioms Rank41.Extn.Four.avoids
