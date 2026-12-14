import DoublePlace

/-! # The central pairs of third degree -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r}


namespace Chart
variable (d : Chart t)

def corePairs := (centered d.thirdMatch r.y).comap ((place t).prodMap (place t))

theorem core_at {u v : r.pairSpace} (m : (u,v) ∈ d.corePairs) (a : V) :
    (t.A a u,t.A a v) ∈ d.stepSpace := by
  have h : (place t u,place t v) ∈ d.thirdMatch := m.1
  exact d.step_match ((match_iff.mp h).2 a)

theorem no_core_line {s : Two} (n : s ≠ 0) {x : r.pairSpace} (u : x ≠ 0)
    (p : along r.pairSpace s x ∈ d.corePairs) : False := by
  let P := inner t (inner t (LinearMap.ker ((d.mix s).comp t.res)))
  have l : LinearMap.range (t.A.flip x) ≤ P := by
    rintro _ ⟨a,rfl⟩
    apply (d.along_step s _).mp
    have e := d.core_at (u := s.1 • x) (v := s.2 • x) p a
    rw [map_smul,map_smul] at e
    exact e
  exact (by decide : ¬2 ≤ 1) ((d.orbit u).trans
    ((Submodule.finrank_mono l).trans (d.twice_bound (d.mix_active n))))

include d in
theorem from_center {f : V →ₗ[ℂ] Tensor 40} (h : f ∈ central t.pool r.y) :
    ∃ u : r.pairSpace, (∀ a b, t.comm a b u = 0) ∧ place t u = f := by
  obtain ⟨u,m,l⟩ := d.first_center h
  exact ⟨u,m,LinearMap.ext fun a => LinearMap.ext fun b => (l a b).symm⟩

theorem core_comm {u v : r.pairSpace} (m : (u,v) ∈ d.corePairs) (a b : V) :
    t.comm a b u = 0 ∧ t.comm a b v = 0 := by
  have h : (place t u,place t v) ∈ centered d.thirdMatch r.y := m
  have q := (match_iff.mp h.1).1
  have k : (place t u r.y,place t v r.y) = (0,0) := h.2
  obtain ⟨x,j,i⟩ := d.from_center (f := place t u) ⟨q.1,congrArg Prod.fst k⟩
  obtain ⟨y,l,o⟩ := d.from_center (f := place t v) ⟨q.2,congrArg Prod.snd k⟩
  rw [← place_inj t i,← place_inj t o]
  exact ⟨j a b,l a b⟩

end Chart

end Rank41.Ten

#print axioms Rank41.Ten.Chart.no_core_line
#print axioms Rank41.Ten.Chart.core_comm
