import SlcNet

/-! # Excluding a second independent image of the kernel vector -/

noncomputable section
namespace Rank41.Slc.Net
open Module Matrix Rank41.Incidence Motion Extn Filter Radial Pencil

variable {X Y : Type} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    [AddCommGroup Y] [Module ℂ Y] [FiniteDimensional ℂ Y]
    (p : Net X Y) {c : V}

theorem big_curve (h : p.Big c) (d : V) :
    ∀ᶠ t : ℂ in cofinite, p.Big (c + t • d) := by
  obtain ⟨n,m,w,e⟩ := h
  have g := (Curve.line c d).map p.x
  have k := (Curve.line c d).bilinear p.A (g.map p.G)
  have v := ((Curve.line c d).map (p.A.flip w)).map p.U.mkQ
  filter_upwards [generic_independent g k (a := 0) (by simpa) (by simpa),
    v.generic_ne (a := 0) (by simpa [Submodule.Quotient.mk_eq_zero] using e)]
    with t ⟨u,q⟩ a
  exact ⟨u,q,w,fun j => a ((Submodule.Quotient.mk_eq_zero _).mpr j)⟩

theorem dense_big {Z : Type} [AddCommGroup Z] [Module ℂ Z]
    (h : p.Big c) (F : V →ₗ[ℂ] Z) {d : V} (nd : F d ≠ 0) :
    DenseTest (fun v => p.Big v ∧ F v ≠ 0) := by
  obtain ⟨t,b,j⟩ := ((p.big_curve h (d-c)).and
    (((Curve.line c (d-c)).map F).generic_ne (a := 1) (by simpa using nd))).exists
  let w := c + t • (d-c)
  intro a
  have poly := (Curve.line a (w-a)).map F
  have b' : ∀ᶠ u : ℂ in cofinite, p.Big (a + u • (w-a)) := by
    have inj : Function.Injective (fun u : ℂ => 1-u) := fun _ _ e => sub_right_injective e
    filter_upwards [inj.tendsto_cofinite.eventually (p.big_curve b (a-w))] with u hu
    change p.Big (w + (1-u) • (a-w)) at hu
    convert hu using 1
    rw [sub_smul,one_smul,smul_sub,smul_sub]
    abel
  exact ⟨w-a,b'.and (poly.generic_ne (a := 1) (by simpa [w] using j))⟩

theorem plane_eq {z : X} (h : p.Big c) (nz : p.B z ≠ 0)
    (az : ∀ d, p.A d z ∈ p.U) (m : p.x c ∉ line (p.B z)) :
    ∃ L : Submodule ℂ X, p.u ∈ L ∧ (∀ v ∈ L, p.A c v ∈ L.map p.B) ∧ z ∈ L ∧
      L.map p.B = line (p.B z) ⊔ line (p.x c) := by
  obtain ⟨_,L,u,a,b,d⟩ := p.big_at h
  have mz := b _ (az c)
  have le : line (p.B z) ⊔ line (p.x c) ≤ L.map p.B :=
    sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr ⟨_,mz,rfl⟩)
      ((Submodule.span_singleton_le_iff_mem _ _).mpr (a _ u))
  have l : line (p.B z) < line (p.B z) ⊔ line (p.x c) :=
    lt_of_le_of_ne le_sup_left (fun e => m
      (e.ge (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))))
  have k := Submodule.finrank_lt_finrank_of_lt l
  rw [finrank_span_singleton nz] at k
  exact ⟨L,u,a,mz,(Submodule.eq_of_le_of_finrank_le le (by omega)).symm⟩

theorem rank_quot {z : X} (h : p.Big c) (nz : p.B z ≠ 0)
    (az : ∀ d, p.A d z ∈ p.U) :
    2 ≤ rk ((line (p.B z)).mkQ.comp p.x) := by
  let T := line (p.B z)
  let D := LinearMap.range p.x
  let F := T.mkQ.comp p.x
  have d : finrank ℂ D = 2 := p.xdim
  obtain ⟨v,nv⟩ : ∃ v, F v ≠ 0 := by
    by_contra! bad
    have a : D ≤ T := by
      rintro _ ⟨w,rfl⟩
      exact (Submodule.Quotient.mk_eq_zero _).mp (bad w)
    have k := (Submodule.finrank_mono a).trans (line_le _)
    omega
  by_contra! low
  have e : p.B z ∈ D := by
    by_contra ne
    have inj : Function.Injective (T.mkQ.domRestrict D) := by
      apply (injective_iff_map_eq_zero _).mpr
      intro x hx
      obtain ⟨s,hs⟩ := Submodule.mem_span_singleton.mp
        ((Submodule.Quotient.mk_eq_zero T).mp hx)
      change s • p.B z = x.val at hs
      by_cases n : s = 0
      · exact Subtype.ext (by rw [← hs,n,zero_smul]; rfl)
      exact False.elim (ne ((D.smul_mem_iff n).mp (hs.symm ▸ x.property)))
    have le : LinearMap.range (T.mkQ.domRestrict D) ≤ LinearMap.range F := by
      rintro _ ⟨⟨x,⟨w,rfl⟩⟩,rfl⟩
      exact ⟨w,rfl⟩
    have t := Submodule.finrank_mono le
    rw [LinearMap.finrank_range_of_inj inj,d] at t
    exact Nat.not_le_of_lt low t
  let R := D.comap p.B
  have sub (a : V) : R ≤ D.comap (p.A a) := by
    intro w hw
    have q := p.dense_big h F nv
    change p.A a w ∈ D
    apply (Submodule.Quotient.mk_eq_zero D).mp
    refine q.linear (D.mkQ.comp (p.A.flip w)) ?_ a
    rintro b ⟨hb,nb⟩
    obtain ⟨L,ub,g,_,eq⟩ := p.plane_eq hb nz az (fun k =>
      nb ((Submodule.Quotient.mk_eq_zero _).mpr k))
    have j : L.map p.B ≤ D := eq.le.trans (sup_le
      ((Submodule.span_singleton_le_iff_mem _ _).mpr e)
      ((Submodule.span_singleton_le_iff_mem _ _).mpr ⟨b,rfl⟩))

    have k : 2 ≤ finrank ℂ (L.map p.B) := by
      have ne : T < L.map p.B := lt_of_le_of_ne (le_sup_left.trans eq.ge) (fun ee =>
        nb ((Submodule.Quotient.mk_eq_zero _).mpr
          (ee.ge (eq.ge (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))))))
      have l := Submodule.finrank_lt_finrank_of_lt ne
      rw [show finrank ℂ T = 1 from finrank_span_singleton nz] at l
      exact l
    have i := Submodule.eq_of_le_of_finrank_le j (d.le.trans k)
    have f : LinearMap.ker p.B ≤ L := by rw [B,p.base]; exact (Submodule.span_singleton_le_iff_mem _ _).mpr ub
    obtain ⟨v,hv,t⟩ := i.ge (show p.B w ∈ D from hw)
    have vw : w - v ∈ LinearMap.ker p.B := by rw [LinearMap.mem_ker,map_sub,t,sub_self]
    exact (Submodule.Quotient.mk_eq_zero _).mpr (j (g w ((L.sub_mem_iff_left hv).mp (f vw))))
  have le := p.small R D d.le sub
  have k : p.u ∈ R := show p.B p.u ∈ D by rw [p.bu]; exact D.zero_mem
  have mp (b) : p.x b ∈ R.map p.B :=
    ⟨_,show p.B (p.G (p.x b)) ∈ D by rw [p.sec _ (p.xm b)]; exact ⟨b,rfl⟩,p.sec _ (p.xm b)⟩
  have j := two_in_map p.nonzero k p.bu nz (fun q =>
    nv ((Submodule.Quotient.mk_eq_zero _).mpr q)) ⟨z,e,rfl⟩ (mp v)
  omega

end Rank41.Slc.Net
