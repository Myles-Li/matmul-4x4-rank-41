import SlcIncidence

/-! # Extending the plane assignment to an alternating tensor -/

noncomputable section
namespace Rank41.Slc
open Module Matrix Rank41.Incidence Motion Extn Radial Pencil Twv Filter

variable {Y : Type} [AddCommGroup Y] [Module ℂ Y]

theorem diagonal_factor (x : V →ₗ[ℂ] Y) (A : V →ₗ[ℂ] V →ₗ[ℂ] Y)
    (h : ∀ c, A c c ∈ line (x c)) {v : V} (nv : x v ≠ 0) :
    ∃ l : V →ₗ[ℂ] ℂ, ∀ c, A c c = l c • x c := by
  obtain ⟨f,hf⟩ := test_normalize nv
  let k := f.comp x
  let l : V →ₗ[ℂ] ℂ := f.comp (A v + A.flip v) - f (A v v) • k
  have n (c) (e : f (x c) = 0) : f (A c c) = 0 := by
    obtain ⟨a,q⟩ := Submodule.mem_span_singleton.mp (h c)
    rw [← q,map_smul,e,smul_zero]
  have eq (c : V) : f (A c c) = f (x c) * l c := by
    have a := n (c - f (x c) • v) (by rw [map_sub,map_smul,map_sub,map_smul,hf,smul_eq_mul,
      mul_one,sub_self])
    simp only [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul] at a
    simp only [l,k,LinearMap.comp_apply,LinearMap.sub_apply,LinearMap.smul_apply,
      LinearMap.add_apply,LinearMap.flip_apply,map_add,smul_eq_mul]
    linear_combination a
  have H : DenseTest (fun c => f (x c) ≠ 0) := by
    intro c
    refine ⟨v,?_⟩
    filter_upwards [eventually_cofinite_ne (-f (x c))] with t ht
    rw [map_add,map_add,map_smul,map_smul,hf,smul_eq_mul,mul_one]
    exact fun e => ht (eq_neg_of_add_eq_zero_right e)
  refine ⟨l,fun c => sub_eq_zero.mp (H.holds (fun w => A w w - l w • x w)
    (fun b d => ((Curve.line b d).bilinear A (Curve.line b d)).sub
      (((Curve.line b d).map l).smul ((Curve.line b d).map x))) ?_ c)⟩
  intro w hw
  obtain ⟨s,hs⟩ := Submodule.mem_span_singleton.mp (h w)
  have p := eq w
  rw [← hs,map_smul,smul_eq_mul,mul_comm] at p
  rw [← hs,mul_left_cancel₀ hw p,sub_self]


variable {n : ℕ} (r : Radial n)

theorem point_line (two : r.I.card = 2) {σ : V →ₗ[ℂ] contents r}
    (T : V →ₗ[ℂ] sys r) (move : ∀ b, (T b).val r.y = σ b)
    {b : V} (h : finrank ℂ (r.onPlane b) ≤ 1) (nb : σ b ≠ 0)
    (ok : Fits r b (σ b)) : (T b).val b ∈ line (σ b) := by
  have p : Fits r b ((T b).val b) := by
    refine ⟨((T b).property b).1,fun a => ?_,((T b).property b).2⟩
    have k := switch (T b) a r.y b
    rwa [move,ok.2.2,add_zero] at k
  obtain ⟨u,hu,eu⟩ := from_data r two ok
  obtain ⟨w,hw,ew⟩ := from_data r two p
  change σ b = encode r u at eu
  change (T b).val b = encode r w at ew
  have nu : u ≠ 0 := fun e => nb (by rw [eu,e,map_zero])
  have eq : line u = r.onPlane b := Submodule.eq_of_le_of_finrank_le
    ((Submodule.span_singleton_le_iff_mem _ _).mpr hu) (by rw [finrank_span_singleton nu]; exact h)
  obtain ⟨s,e⟩ := Submodule.mem_span_singleton.mp (eq.ge hw)
  exact Submodule.mem_span_singleton.mpr ⟨s,by rw [eu,ew,← map_smul,e]⟩

theorem all_line (two : r.I.card = 2) (g : r.Covered) (sm : finrank ℂ r.simult = 12)
    {σ : sys r} (m : LinearMap.ker σ.val = line r.y) (T : V →ₗ[ℂ] sys r)
    (move : ∀ b, (T b).val r.y = σ.val b) (b : V) :
    (T b).val b ∈ line (σ.val b) := by
  by_cases n : σ.val b = 0
  · obtain ⟨v,hv⟩ := Submodule.mem_span_singleton.mp (m.le (LinearMap.mem_ker.mpr n))
    rw [show (T b).val b = v • (T b).val r.y from
      (congrArg (T b).val hv.symm).trans (map_smul _ _ _),move,n,smul_zero]
    exact Submodule.zero_mem _
  by_contra bad
  obtain ⟨a,_,h⟩ := r.moving_choice general_all
  let q := (sys r).subtype.comp T
  let f := fun t : ℂ => b - t • a
  have l : Curve f := (Curve.const b).sub (Curve.id.smul (Curve.const a))
  have w := generic_independent (l.map σ.val) (l.bilinear q l) (a := 0)
    (by simpa [f]) (by simpa [f,q] using bad)
  obtain ⟨t,⟨u,v⟩,j⟩ := (w.and (keep_rank (r.slice a) (r.slice b))).exists
  have e : r.slice b - t • r.slice a = r.slice (f t) := by
    apply LinearMap.ext
    intro x
    change r.pairedGrid x b - t • r.pairedGrid x a = r.pairedGrid x (b - t • a)
    rw [map_sub,map_smul]
  rw [e] at j
  have small := kernel_small r g sm h
  have d : finrank ℂ (r.onPlane (f t)) ≤ 1 := by
    have x := (r.slice a).finrank_range_add_finrank_ker
    have y := (r.slice (f t)).finrank_range_add_finrank_ker
    unfold rk at j
    unfold onPlane at *
    omega
  have z : σ.val r.y = 0 :=
    LinearMap.mem_ker.mp (m.ge (Submodule.mem_span_singleton_self _))
  exact v (point_line r two T move d u ⟨(σ.property _).1,switch_zero σ z _,(σ.property _).2⟩)

structure Family where
  A : V →ₗ[ℂ] V →ₗ[ℂ] contents r
  alt : ∀ a b, A a b = -A b a
  section_mem : ∀ a, A a ∈ sys r
  inj : LinearMap.ker (A r.y) = line r.y

theorem extend (two : r.I.card = 2) (g : r.Covered) (sm : finrank ℂ r.simult = 12)
    (peak : Generic r.F r.y)
    {D : V →ₗ[ℂ] r.pairSpace} (f : LinearMap.ker D = line r.y)
    (d : ∀ c, D c ∈ r.onPlane c) : Nonempty (Family r) := by
  let σ : sys r := ⟨_,encode_section r two g sm d⟩
  have k : LinearMap.ker σ.val = line r.y := by
    rw [← f]
    ext c
    exact ⟨fun h => encode_inj r two (show encode r (D c) = encode r 0 from
      (LinearMap.mem_ker.mp h).trans (map_zero _).symm),fun h =>
      LinearMap.mem_ker.mpr (show encode r (D c) = 0 by rw [LinearMap.mem_ker.mp h,map_zero])⟩
  have ny : σ.val r.y = 0 :=
    LinearMap.mem_ker.mp (k.ge (Submodule.mem_span_singleton_self _))
  obtain ⟨T,mt⟩ := move_section peak σ ny
  let A := (sys r).subtype.comp T
  obtain ⟨u,nu⟩ := second (x := r.y) (show 2 ≤ finrank ℂ V by rw [dimV]; decide)
  have su : σ.val u ≠ 0 := fun h => nu (k.le h)
  obtain ⟨l,hl⟩ := diagonal_factor σ.val A (all_line r two g sm k T mt) su
  let B := A - l.smulRight σ.val
  have z (c) : B c c = 0 := sub_eq_zero.mpr (hl c)
  have alt (a b) : B a b = -B b a := by
    have e := z (b+a)
    simp only [map_add,LinearMap.add_apply,z,zero_add,add_zero] at e
    exact eq_neg_of_add_eq_zero_left e
  refine ⟨⟨B,alt,(fun a => (sys r).sub_mem (T a).property
    ((sys r).smul_mem (l a) σ.property)),?_⟩⟩
  rw [← k]
  ext b
  rw [LinearMap.mem_ker,LinearMap.mem_ker,alt,neg_eq_zero]
  have e : B b r.y = σ.val b := by
    change (T b).val r.y - l b • σ.val r.y = _
    rw [mt,ny,smul_zero,sub_zero]
  rw [e]

end Rank41.Slc

#print axioms Rank41.Slc.extend
