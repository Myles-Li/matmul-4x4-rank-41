import TwinColumn

/-! # A bound on both sides of the reverse projection -/

noncomputable section
namespace Rank41.Radial
open Module Matrix Rank41.Incidence
variable {n : ℕ} (r : Radial n)


def rowTest (U : Submodule ℂ V) (t : ℂ) : V × V →ₗ[ℂ] U →ₗ[ℂ] ℂ :=
  (U.subtype.lcomp ℂ ℂ).comp ((dotProductBilin ℂ ℂ).comp
    (LinearMap.fst ℂ V V + t • LinearMap.snd ℂ V V))

theorem rowTest_bound {Z : Type} [AddCommMonoid Z] [Module ℂ Z] [Module.Finite ℂ Z]
    (U : Submodule ℂ V) (t : ℂ) (L : V × V →ₗ[ℂ] Z) (onto : Function.Surjective L)
    (p : ∀ y z : V, (∀ u ∈ U, (y + t • z) ⬝ᵥ u = 0) → L (y,z) = 0) :
    finrank ℂ Z ≤ finrank ℂ U := by
  let : AddCommGroup Z := Module.addCommMonoidToAddCommGroup ℂ
  have h : rk L ≤ rk (rowTest U t) := by
    apply rk_mono
    rintro ⟨y,z⟩ e
    exact p y z (fun u hu => LinearMap.congr_fun e ⟨u,hu⟩)
  have v := h.trans (Submodule.finrank_le _)
  rw [rk,LinearMap.range_eq_top.mpr onto,finrank_top,finrank_linearMap,finrank_self,mul_one] at v
  exact v

theorem reverse_count {s : Radial n} (m : r.Mirror s) {t : ℂ}
    {w : V} (a : r.score w = -t) (b : r.scoreN w = 1) :
    finrank ℂ r.G ≤ finrank ℂ (LinearMap.range (r.watchMove s.p)) +
      finrank ℂ (LinearMap.range ((r.shadowQ s.p).comp (r.watchMove w))) +
        finrank ℂ (s.slots (r.across m t)) := by
  let R := LinearMap.range (r.watchMove s.p)
  let L := (r.shadowQ s.p).comp (r.watchMove w)
  let T := LinearMap.range L
  let D := T.mkQ.comp (R.mkQ.comp r.imageJ.mkQ)
  have onto : Function.Surjective D := T.mkQ_surjective.comp
    (R.mkQ_surjective.comp r.imageJ.mkQ_surjective)
  have low : finrank ℂ ((r.G ⧸ R) ⧸ T) ≤ finrank ℂ (s.slots (r.across m t)) := by
    apply rowTest_bound _ t D onto
    intro y z p
    apply (Submodule.Quotient.mk_eq_zero T).mpr
    by_contra bad
    obtain ⟨f,hf,k⟩ := Submodule.exists_le_ker_of_notMem bad
    have l : r.Lost s.p w (f.comp R.mkQ) := by
      refine ⟨fun e => hf (LinearMap.congr_fun e (r.imageJ.mkQ (y,z))),?_,fun u => k ⟨u,rfl⟩⟩
      intro u
      rw [LinearMap.comp_apply,show R.mkQ (r.watchMove s.p u) = 0 from
        (Submodule.Quotient.mk_eq_zero _).mpr ⟨u,rfl⟩,map_zero]
    obtain ⟨u,hu,_,e⟩ := r.lost_row m a b l
    exact hf ((e y z).trans (p u hu))
  have i := R.finrank_quotient_add_finrank
  have j := T.finrank_quotient_add_finrank
  exact (show ∀ a b c d e f : ℕ, a + b = c → d + e = a → d ≤ f → c ≤ b + e + f by
    intros; omega) _ _ _ _ _ _ i j low

theorem reverse_total {s : Radial n} (m : r.Mirror s) (t : ℂ) :
    3 * finrank ℂ r.G ≤ 4 * finrank ℂ r.Q + 2 * finrank ℂ (s.slots (r.across m t)) := by
  obtain ⟨u,v,d⟩ := m.front.row
  obtain ⟨w,hw⟩ := d.onto (-t,1)
  have c := r.reverse_count m (w := w) (t := t) (congrArg Prod.fst hw) (congrArg Prod.snd hw)
  have e := r.twin_size (q := s.p) m.front m.scores
  have b := r.shadow_size (q := s.p) m.scores w
  have k := (r.watchMove s.p).finrank_range_add_finrank_ker
  omega

theorem reverse_sixteen {s : Radial n} (m : r.Twin s) (small : finrank ℂ s.simult ≤ 16) :
    3 * finrank ℂ r.G ≤ 4 * finrank ℂ r.Q + 4 := by
  obtain ⟨t,h⟩ := m.sees
  have k := s.slot_limit (z := r.across m.toMirror t) m.back.cov small
    (fun e => r.axis_ne t (congrArg Subtype.val e)) h
  have p := r.reverse_total m.toMirror t
  omega

end Rank41.Radial

#print axioms Rank41.Radial.reverse_total
#print axioms Rank41.Radial.reverse_sixteen
