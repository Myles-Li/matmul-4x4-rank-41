import TwvPairSquare

/-! # Lifting coefficient rows with zero correction -/

noncomputable section
namespace Rank41.Twv
open Module Matrix Rank41.Incidence Rank41.Radial
variable {n : ℕ} {r : Radial n}


namespace Frame
variable (t : Frame r)

def Stable : Prop := ∀ u, t.res u = 0 → ∀ c, t.res (t.A c u) = 0

theorem flat_eq : t.flat = LinearMap.ker t.res := by
  ext u
  rw [t.flat_iff,LinearMap.mem_ker]
  exact ⟨fun h => LinearMap.ext fun x => LinearMap.ext fun a => h x a,
    fun h x a => LinearMap.congr_fun (LinearMap.congr_fun h x) a⟩

theorem plain_iff (u : r.pairSpace) :
    Plain r.F r.i r.j (t.base u) ↔ ∀ c, t.res (t.A c u) = 0 := by
  refine ⟨fun h c => ?_,fun h => ⟨t.base_legal u,?_⟩⟩
  · rw [← pulse_base]
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro a
    rw [pulse_eq,h.2]
    rfl
  apply LinearMap.ext
  intro a
  exact LinearMap.ext (vanish_form (P := (t.base u).2 a) (fun x c =>
    pulse_zero ((pulse_base t u c).trans (h c)) x a))

theorem normal_lift (two : r.I.card = 2) (wide : Wide r.F r.y)
    {u : r.pairSpace} (hu : ∀ c, t.res (t.A c u) = 0) :
    ∃ T, Compatible r.F r.i r.j T ∧ T r.y = t.base u ∧ T t.b = 0 ∧
      ∀ c, ∃ v, t.res v = 0 ∧ t.base v = T c := by
  obtain ⟨U,hU,uy,_⟩ := t.field_lifts two wide u
  have e := hU.switch t.b r.y
  rw [uy,pulse_base,hu] at e
  obtain ⟨w,hw⟩ := t.exact_base two (hU.1 _) e
  let T := U + (-1 : ℂ) • t.field w
  have l : Compatible r.F r.i r.j T :=
    (system r.F r.i r.j).add_mem hU
      ((system r.F r.i r.j).smul_mem _ (t.field_ok two w))
  have ty : T r.y = t.base u := by
    rw [show T = _ from rfl,LinearMap.add_apply,LinearMap.smul_apply,t.field_y,uy,smul_zero,add_zero]
  have tb : T t.b = 0 := by
    rw [show T = _ from rfl,LinearMap.add_apply,LinearMap.smul_apply,t.field_b,hw]
    exact (congrArg (· + (-1 : ℂ) • U t.b) (one_smul ℂ (U t.b)).symm).trans
      (by rw [← add_smul,add_neg_cancel,zero_smul])
  refine ⟨T,l,ty,tb,?_⟩
  intro c
  have y := l.switch c r.y
  rw [ty,pulse_base,hu] at y
  obtain ⟨v,hv⟩ := t.exact_base two (l.1 _) y
  refine ⟨v,?_,hv⟩
  have b := l.switch c t.b
  rwa [tb,← hv,pulse_base,t.normalized,map_zero] at b

end Frame

end Rank41.Twv

#print axioms Rank41.Twv.Frame.flat_eq
#print axioms Rank41.Twv.Frame.plain_iff
#print axioms Rank41.Twv.Frame.normal_lift
