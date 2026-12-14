import SharedTest
import PlaneRank

/-! # From a single transmitted row to a common five-dimensional space -/

noncomputable section
namespace Rank41.Radial
open Module Matrix Rank41.Incidence
variable {n : ℕ} (r : Radial n)

open Restriction Pencil

open Filter Topology
open scoped Matrix.Norms.Elementwise


def Ample (s : Radial n) : Prop :=
  ∀ a : ℂ, ∃ w : V, r.score w = -a ∧ r.scoreN w = 1 ∧
    2 ≤ finrank ℂ (r.transmitting s (r.axis a) w)

def Concentrated (s : Radial n) : Prop :=
  r.TwoAt s ∧ ∀ B : s.pairSpace, B ∈ s.onPlane r.p → ∃ D, s.LiftsTo B.val (trMat r.P) D

variable {r s : Radial n}

theorem Ample.two_at (h : r.Ample s) : r.TwoAt s := by
  intro a
  obtain ⟨_,_,_,k⟩ := h a
  exact k.trans (Submodule.finrank_mono r.trans_le)

theorem ManyRows.ample (m : r.Mirror s) (h : r.ManyRows) : r.Ample s := by
  intro a
  obtain ⟨u,v,d⟩ := m.front.row
  obtain ⟨w,e⟩ := d.onto (-a,1)
  have i : r.score w = -a := congrArg Prod.fst e
  have j : r.scoreN w = 1 := congrArg Prod.snd e
  exact ⟨w,i,j,r.transmit_two m i j h⟩

theorem Seventeen.threshold (m : r.Mirror s) (h : r.Seventeen) (k : ¬r.Ample s) :
    5 ≤ finrank ℂ (LinearMap.range (r.sharedTest s.p)) := by
  obtain ⟨_,_,_,_,q,g⟩ := h
  unfold Ample at k
  push Not at k
  obtain ⟨t,k⟩ := k
  obtain ⟨u,v,l⟩ := m.front.row
  obtain ⟨w,p⟩ := l.onto (-t,1)
  have i : r.score w = -t := congrArg Prod.fst p
  have j : r.scoreN w = 1 := congrArg Prod.snd p
  have o := k w i j
  have c := r.transmitting_count m i j
  have e := r.twin_size (q := s.p) m.front m.scores
  have d := r.shadow_size (q := s.p) m.scores w
  have a := (r.watchMove s.p).finrank_range_add_finrank_ker
  have t' := Submodule.finrank_map_le (LinearMap.fst ℂ V V) (r.transmitting s (r.axis t) w)
  have z := r.shared_rank s.p
  unfold rk at z
  omega

theorem Seventeen.one (m : r.Mirror s) (h : r.Seventeen) {a : ℂ} {w : V}
    (i : r.score w = -a) (j : r.scoreN w = 1) :
    ∃ p ∈ r.transmitting s (r.axis a) w, p ≠ 0 := by
  obtain ⟨_,_,_,_,q,g⟩ := h
  apply Submodule.exists_mem_ne_zero_of_ne_bot
  intro b
  have c := r.transmitting_count m i j
  rw [b,Submodule.map_bot,finrank_bot] at c
  have e := r.twin_size (q := s.p) m.front m.scores
  have d := r.shadow_size (q := s.p) m.scores w
  have a := (r.watchMove s.p).finrank_range_add_finrank_ker
  omega

theorem Mirror.joint (m : r.Mirror s) :
    LinearMap.range (r.sharedTest s.p) ≤ r.jointPlane s := by
  rintro _ ⟨v,rfl⟩
  obtain ⟨B,b,c,_⟩ := m.common_mem v
  exact ⟨B,c,b⟩

theorem Mirror.concentrated (m : r.Mirror s) (de : finrank ℂ s.E ≤ 3)
    (lo : 5 ≤ finrank ℂ (LinearMap.range (r.sharedTest s.p)))
    (hi : finrank ℂ (s.onPlane r.p) ≤ finrank ℂ s.E + 2) : r.Concentrated s := by
  have u := Submodule.finrank_mono m.joint
  rw [jointPlane_dim] at u
  have eq := Submodule.eq_of_le_of_finrank_le m.joint (by rw [jointPlane_dim];omega)
  constructor
  · intro a
    have h := plane_rows m a
    omega
  intro B b
  have mem : B.val ∈ r.jointPlane s := ⟨B,b,rfl⟩
  obtain ⟨v,hv⟩ := eq.ge mem
  rw [← hv]
  obtain ⟨_,_,_,h⟩ := m.common_mem v
  exact h

theorem Limits.reverse_high {b : Prop} {e h f j c g d a : ℕ} (l : Limits b e h f j c g d a)
    (x : 17 ≤ a) (y : 3*g ≤ 4*c + 4) : e ≤ 3 := by
  have t := l.high (by omega)
  have p := l.dg
  have q := l.da
  omega

theorem Twin.dichotomy {r s : Radial 40} (m : r.Twin s) (o : r.Selected)
    (p : s.Selected) (g : Screened r.F r.y) (g' : Screened s.F s.y)
    (f : r.BroadColumns) (h : 16 ≤ finrank ℂ r.simult) :
    r.Ample s ∨ (r.Seventeen ∧ r.Concentrated s) := by
  rcases o.high f h with a|a
  · exact Or.inl (a.ample m.toMirror)
  by_cases k : r.Ample s
  · exact Or.inl k
  have b := m.high_opposite o f h
  have d := m.toMirror.reverse.coarse p g' (o.limits.high h).1
  have e := p.limits.reverse_high b d
  exact Or.inr ⟨a,m.toMirror.concentrated e (a.threshold m.toMirror k)
    (m.toMirror.plane_le o g (p.limits.high (by omega)).1)⟩

end Rank41.Radial

#print axioms Rank41.Radial.Twin.dichotomy
#print axioms Rank41.Radial.Seventeen.one
