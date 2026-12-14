import ExtnMeeting

/-! # The fixed physical eight-space and the span of two shots -/

noncomputable section
namespace Rank41.Extn
open Module Matrix Rank41.Incidence Radial Motion Pencil Filter
variable {n : ℕ} (r : Radial n)

def active (r : Radial n) : Submodule ℂ (Words n) where
  carrier := {w | ∀ i ∈ r.I, w i = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' {u v} h k i hi := by rw [Pi.add_apply,h i hi,k i hi,add_zero]
  smul_mem' c w h i hi := by rw [Pi.smul_apply,h i hi,smul_zero]

variable {r} {b : V} {B W : r.pairSpace}

theorem diag_active (g : r.Covered) (b : V) (u : Words n) (x : T) :
    diagonal (reads r b) u x ∈ active r := by
  intro i hi
  rw [diagonal_apply,reads_apply,r.panel_off g _ _ i (r.silent _ hi),mul_zero]

theorem energy_zero (a : Good r b) {w : Words n} (m : w ∈ active r)
    (z : energy r b w = 0) : w ∈ r.thin b := by
  have val (t u : ℂ) : r.decode (t • r.X + u • r.P) w = 0 := by
    have h : r.decode (r.panel b (radial t u)) w = 0 := LinearMap.congr_fun z (radial t u)
    rw [panel_apply] at h
    change r.decode (r.surface b 0 + (t • r.X + u • r.P)) w = 0 at h
    rwa [map_zero,zero_add] at h
  have x := val 1 0
  have y := val 0 1
  rw [one_smul,zero_smul,add_zero] at x
  rw [zero_smul,one_smul,zero_add] at y
  have eq : r.scale r.X w = w := by
    funext i
    rw [r.scale_apply]
    by_cases h : r.F.left i r.X = 0
    · rw [m i ((mem_zeros _ _).mpr h),mul_zero]
    rw [div_self h,one_mul]
  change out r.F (r.scale r.X w) = 0 at x
  rw [eq] at x
  exact thin_energy a.cov a.indep ⟨(r.memS _).mpr ⟨x,m⟩,y⟩ z

def pulse (r : Radial n) (b : V) (u : Words n) : Sheet :=
  (energy r b).comp (diagonal (reads r b) u)

theorem pulse_right (r : Radial n) (b : V) (B : r.pairSpace) :
    pulse r b (rightWord r B) = heat r b B := by unfold pulse; rw [diagonal_shot]; rfl

theorem Good.cover_raw (a : Good r b) {u v : Words n}
    (f : LinearPencil.Free (diagonal (reads r b) u) (diagonal (reads r b) v))
    (d : finrank ℂ (localRelations (reads r b) u) ≤ 2)
    (s : finrank ℂ (LinearMap.range (pulse r b u) ⊔ LinearMap.range (pulse r b v) :
      Submodule ℂ Channel) ≤ 2) :
    r.thin b ≤ LinearMap.range (diagonal (reads r b) u) ⊔ LinearMap.range (diagonal (reads r b) v) ∧
      Nonempty (Match (reads r b) u v) := by
  let D := LinearMap.range (pulse r b u) ⊔ LinearMap.range (pulse r b v)
  let S := active r ⊓ D.comap (energy r b)
  have sub : LinearMap.range (diagonal (reads r b) u) ⊔ LinearMap.range (diagonal (reads r b) v) ≤
      S := by
    apply sup_le
    · rintro _ ⟨x,rfl⟩
      exact ⟨diag_active a.cov _ _ _,Submodule.mem_sup_left ⟨x,rfl⟩⟩
    rintro _ ⟨x,rfl⟩
    exact ⟨diag_active a.cov _ _ _,Submodule.mem_sup_right ⟨x,rfl⟩⟩
  let L := (energy r b).domRestrict S
  have k : (LinearMap.ker L).map S.subtype ≤ r.thin b := by
    rintro _ ⟨x,hx,rfl⟩
    exact energy_zero a x.property.1 hx
  have t := Submodule.finrank_mono k
  rw [Submodule.finrank_map_subtype_eq,r.dim_thin a.normal.1] at t
  have v : LinearMap.range L ≤ D := by rintro _ ⟨x,rfl⟩; exact x.property.2
  have w := (Submodule.finrank_mono v).trans s
  have e := LinearMap.finrank_range_add_finrank_ker (K := ℂ) (V := S) (V₂ := Channel) L
  obtain ⟨g,⟨m⟩⟩ := meeting f d sub (by omega)
  refine ⟨le_trans ?_ g,⟨m⟩⟩
  intro h hh
  refine ⟨((r.memS h).mp (r.real_sub hh.1).1).2,?_⟩
  change energy r b h ∈ D
  rw [energy_thin a.cov hh]
  exact D.zero_mem

theorem Good.meet (a : Good r b) {u v : Words n}
    (f : LinearPencil.Free (diagonal (reads r b) u) (diagonal (reads r b) v))
    (d : finrank ℂ (localRelations (reads r b) u) ≤ 2)
    (s : finrank ℂ (LinearMap.range (pulse r b u) ⊔ LinearMap.range (pulse r b v) :
      Submodule ℂ Channel) ≤ 2) :
    ∃ m : Match (reads r b) u v, determinant m.P m.L ∈ allRelations r b := by
  obtain ⟨sub,⟨m⟩⟩ := a.cover_raw f d s
  exact ⟨m,m.mem sub⟩

theorem Plays.both {R : Room} {A B : Sheet} (h : Plays R A) (k : Plays R B) :
    finrank ℂ (LinearMap.range A ⊔ LinearMap.range B : Submodule ℂ Channel) ≤ 2 := by
  by_cases a : 2 ≤ rk A
  · rw [sup_eq_left.mpr (h.agree a k)]; exact h.small
  by_cases b : 2 ≤ rk B
  · rw [sup_eq_right.mpr (k.agree b h)]; exact k.small
  apply ((LinearMap.range A).finrank_add_le_finrank_add_finrank (LinearMap.range B)).trans
  unfold rk at a b
  omega

theorem Good.local_size (a : Good r b) (t : Travels r b r.simult)
    (m : B ∈ r.onPlane b) (n : B ≠ 0) (s : SquareOf (heat r b B)) :
    finrank ℂ (localRelations (reads r b) (rightWord r B)) ≤ 2 :=
  a.two_relations t m n s ⟨fun _ h => h.1,fun _ h => h.2⟩

theorem Good.determinant (a : Good r b) (t : Travels r b r.simult)
    (m : B ∈ r.onPlane b) (nB : B ≠ 0) (s : SquareOf (heat r b B))
    (w : W ∈ r.onPlane b) (nw : heat r b W ∉ line (heat r b B)) :
    ∃ j : Match (reads r b) (rightWord r B) (rightWord r W),
      Extn.determinant j.P j.L ∈ allRelations r b := by
  have n : W ∉ line B := by
    intro h
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp h
    exact nw (Submodule.mem_span_singleton.mpr ⟨_,(map_smul _ c B).symm⟩)
  apply a.meet _ (a.local_size t m nB s)
  · rw [pulse_right,pulse_right]
    exact (a.plays m).both (a.plays w)
  rw [diagonal_shot,diagonal_shot]
  exact free_shot a.normal nB n

end Rank41.Extn

#print axioms Rank41.Extn.Good.determinant
