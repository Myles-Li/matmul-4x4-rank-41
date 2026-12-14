import TwvSlices

/-! # A proper nonzero correction layer has dimension one -/

noncomputable section
namespace Rank41.Twv
open Module Matrix Rank41.Incidence Rank41.Radial
variable {n : ℕ} {r : Radial n}


theorem line_scale {X : Type} [AddCommMonoid X] [Module ℂ X]
    [Module.Finite ℂ X] {G : Submodule ℂ X} (d : finrank ℂ G = 1)
    {x y : X} (m : x ∈ G) (nx : x ≠ 0) (h : y ∈ G) :
    ∃ a : ℂ, a • x = y := by
  let _ := Module.addCommMonoidToAddCommGroup ℂ (M := X)
  have e : Submodule.span ℂ {x} = G :=
    Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr m)
      (by rw [d,finrank_span_singleton nx])
  rw [← e] at h
  exact Submodule.mem_span_singleton.mp h

theorem short_ker {X Y : Type} [AddCommMonoid X] [Module ℂ X] [Module.Finite ℂ X]
    [AddCommMonoid Y] [Module ℂ Y] [Module.Finite ℂ Y]
    (f : X →ₗ[ℂ] Y) (h : finrank ℂ Y < finrank ℂ X) :
    ∃ x : X, x ≠ 0 ∧ f x = 0 := by
  let _ := Module.addCommMonoidToAddCommGroup ℂ (M := X)
  let _ := Module.addCommMonoidToAddCommGroup ℂ (M := Y)
  obtain ⟨x,hx,nx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := f) h)
  exact ⟨x,nx,hx⟩

namespace Frame
variable (t : Frame r)

theorem zero_section (dim : finrank ℂ t.live = 1)
    (k : finrank ℂ (LinearMap.ker t.res) = 2) (h : t.nullRows = ⊥) (c : V) :
    ∃ (u : r.pairSpace) (d : V), t.res u = 0 ∧ t.res (t.A c u) = 0 ∧
      t.res (t.A d u) ≠ 0 := by
  let K := LinearMap.ker t.res
  let f := ((t.res.comp (t.A c)).domRestrict K).codRestrict t.live
    (fun x => t.gen x.property c)
  obtain ⟨u,nu,hu⟩ := short_ker f (by rw [dim]; change 1 < finrank ℂ (LinearMap.ker t.res); omega)
  obtain ⟨d,hd⟩ : ∃ d, t.res (t.A d u.val) ≠ 0 := by
    by_contra! no
    exact nu (Subtype.ext (t.null_inj h no))
  exact ⟨u.val,d,u.property,congrArg Subtype.val hu,hd⟩

theorem base_proper (dim : finrank ℂ t.live = 1)
    {u : r.pairSpace} {c d : V} (z : t.res u = 0) (w : t.res (t.A c u) = 0)
    (p : t.res (t.A d u) ≠ 0) {v : r.pairSpace} (hv : t.res v ∈ t.live) :
    t.res (t.A c v) ∈ t.live := by
  obtain ⟨a,ha⟩ := line_scale dim (t.gen z d) p hv
  have q : t.res (v + (-a) • t.A d u) = 0 := by
    rw [map_add,map_smul,← ha,← add_smul,add_neg_cancel,zero_smul]
  have m := t.gen q c
  rw [map_add,map_smul,map_add,map_smul,t.res_switch u] at m
  have f := t.live.add_mem m (t.live.smul_mem a (t.gen w d))
  rwa [add_assoc,← add_smul,neg_add_cancel,zero_smul,add_zero] at f

end Frame

end Rank41.Twv

#print axioms Rank41.Twv.line_scale
#print axioms Rank41.Twv.Frame.zero_section
#print axioms Rank41.Twv.Frame.base_proper
