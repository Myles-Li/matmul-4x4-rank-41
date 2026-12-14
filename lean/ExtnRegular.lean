import ExtnSupport

/-! # The leakage form of a square is outside the radical -/

noncomputable section
namespace Rank41.Extn
open Module Matrix Rank41.Incidence Radial Motion Pencil Filter
variable {n : ℕ} (r : Radial n)

variable {r} {b : V} {B W : r.pairSpace}

theorem Good.regular_minor (a : Good r b) (t : Travels r b r.simult)
    (m : B ∈ r.onPlane b) (nB : B ≠ 0) (s : SquareOf (heat r b B))
    (w : W ∈ r.onPlane b) (nw : heat r b W ∉ line (heat r b B))
    (j : Match (reads r b) (rightWord r B) (rightWord r W))
    (mem : Extn.determinant j.P j.L ∈ allRelations r b) :
    Extn.determinant j.P j.L s.l ≠ 0 := by
  intro z
  obtain ⟨k⟩ := companion (a.plays m) (a.plays w) s
  have e := determinant_zero j.free z
  have px (x) : k.p (j.L x) = 0 := by
    by_cases h : k.p = 0
    · rw [h]; rfl
    have q := j.eq x
    rw [diagonal_shot,diagonal_shot] at q
    have eq : heat r b W (j.L x) = 0 := (congrArg (energy r b) q.symm).trans
      ((s.zero_iff _).mpr (e x).1)
    rw [k.eq,(e x).2,zero_smul,zero_add] at eq
    exact (smul_eq_zero.mp eq).resolve_right (k.live h).1
  let Q := Extn.determinant j.P j.L
  have sym : Sym Q := mem.1
  have kl : Q s.l ∈ joint s.l k.p := by
    rw [show Q s.l = 0 from z]; exact Submodule.zero_mem _
  have kp : Q k.p ∈ joint s.l k.p := by
    apply LinearMap.mem_ker.mpr
    refine Prod.ext (show s.l (Q k.p) = 0 by rw [sym,z,map_zero]) ?_
    change k.p (minor _ _ _ _ k.p) = 0
    rw [minor_eval,px,px,mul_zero,mul_zero,sub_zero,mul_zero]
  exact determinant_ne j.free ((a.allows t m w nw k).detect a m nB sym
    ((a.respects_all m).2 _ mem) kl kp)

theorem spans_small {X : Type} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    {S : Submodule ℂ X} (h : finrank ℂ S ≤ 1) {x : X} (m : x ∈ S) (n : x ≠ 0) :
    S = line x :=
  (Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr m)
    (h.trans (finrank_span_singleton n).ge)).symm

theorem Good.regular (a : Good r b) (t : Travels r b r.simult)
    (m : B ∈ r.onPlane b) (nB : B ≠ 0) (s : SquareOf (heat r b B))
    {Q : Quad} (mem : Q ∈ allRelations r b) (n : Q ≠ 0) : Q s.l ≠ 0 := by
  obtain ⟨W,w,nw⟩ := a.other m
  obtain ⟨j,h⟩ := a.determinant t m nB s w nw
  have r₁ := a.regular_minor t m nB s w nw j h
  rw [spans_small (X := Quad) (a.unique t) mem n] at h
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp h
  intro z
  exact r₁ (by rw [← hc,LinearMap.smul_apply,z,smul_zero])

theorem Good.nonempty (a : Good r b) (t : Travels r b r.simult) :
    ∃ Q ∈ allRelations r b, Q ≠ 0 := by
  obtain ⟨B,m,nB,⟨s⟩⟩ := a.root
  obtain ⟨W,w,nw⟩ := a.other m
  obtain ⟨j,h⟩ := a.determinant t m nB s w nw
  exact ⟨_,h,determinant_ne j.free⟩

end Rank41.Extn

#print axioms Rank41.Extn.Good.regular
#print axioms Rank41.Extn.Good.nonempty
