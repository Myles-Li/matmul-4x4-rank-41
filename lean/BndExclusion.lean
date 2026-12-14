import BndShared
import BndVisible
import BndLoss
import HighChart

/-! # The four-row case with at least five paired rows -/

noncomputable section
namespace Rank41.Radial
open Module Matrix Rank41.Incidence Restriction Pencil

variable {r s : Radial 40}

namespace Bnd

theorem detected (m : r.Mirror s) (full : r.H = ⊤) (small : finrank ℂ r.Q ≤ 4)
    (no : ¬s.HasPair) {t : ℂ} (see : Sees s.F (r.axis t))
    {f : r.G →ₗ[ℂ] ℂ} {u : V} (nu : u ≠ 0) (atv : At r t f u) :
    (∀ x, f (r.watchMove s.p x) = 0) ∧
    2 ≤ finrank ℂ (LinearMap.range (r.shared s.p)) := by
  obtain ⟨v,p⟩ := column_of_test m full (z := r.across m t) (r.axis_ne t) nu (finite_test atv)
  obtain ⟨x,hx⟩ := p.hits_p see small
  refine ⟨?_,p.shared_rank x hx no⟩
  intro y
  obtain ⟨w,rfl⟩ := r.both.mkQ_surjective y
  change f (r.watch (r.decode (r.dir s.p) w.val)) = 0
  rw [← r.watch_pair atv,qdir m,← hx]
  exact p.vanishes x _ w.property

theorem strict (m : r.Twin s) (full : r.H = ⊤) (small : finrank ℂ r.Q ≤ 4)
    (size : 4 < finrank ℂ r.W + finrank ℂ r.G) (no : ¬s.HasPair) : False := by
  obtain ⟨a,b,ab,sa,sb⟩ := two_visible m
  obtain ⟨f,u,nf,nu,p⟩ := all_roots m.front.cov size a
  obtain ⟨g,v,_,nv,q⟩ := all_roots m.front.cov size b
  obtain ⟨l,big⟩ := detected m.toMirror full small no sa nu p
  obtain ⟨e,_⟩ := detected m.toMirror full small no sb nv q
  exact no (reverse_loss m.toMirror small big (two_losses ab nf nv p q _ l e))

end Bnd

theorem Twin.no_five (m : r.Twin s) (a : r.Selected) (b : s.Selected) (full : r.BroadColumns)
    (h : finrank ℂ r.H = 4) (e : 5 ≤ finrank ℂ r.E) (f : finrank ℂ r.pairSpace ≤ 6)
    (g : finrank ℂ r.Q ≤ finrank ℂ r.G) (lo : 3 ≤ finrank ℂ r.G)
    (d : finrank ℂ r.simult ≤ 15) : False := by
  have hs : finrank ℂ s.simult ≤ 15 := by
    by_contra! high
    have := (m.toMirror.reverse.opposite b a high).1
    omega
  have no := s.no_pair b.reg m.back.cov (by decide) hs
  have full' := r.full_H h.ge
  have w := a.limits.de
  have q := a.limits.dc
  by_cases small : finrank ℂ r.Q ≤ 3
  · obtain ⟨z,u,v,p⟩ := Bnd.some_column m.toMirror full' (by omega) (by omega)
    exact p.not_small a b full small
  exact Bnd.strict m full' (by omega) (by omega) no

end Rank41.Radial

#print axioms Rank41.Radial.Bnd.strict
#print axioms Rank41.Radial.Twin.no_five
