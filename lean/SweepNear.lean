import SweepDetection

/-! # Stability of the radial tests -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r} (d : Chart t)


open Filter Topology Seven
open scoped Matrix.Norms.Elementwise

namespace Chart

def condition (b : V) (x : Six) :=
  d.radial b x = 0 ∧ ∀ a : V, d.decodeMap (vecMulVec (adapt r a b) b) x = 0

theorem closed_condition (v : V) :
    IsClosed {q : ℂ × Six | d.condition (step r.y v q.1) q.2} := by
  have u : Continuous (fun q : ℂ × Six => step r.y v q.1) :=
    (cont_step r.y v).comp continuous_fst
  have l : IsClosed {q : ℂ × Six | d.radial (step r.y v q.1) q.2 = 0} :=
    isClosed_eq (bilinear_cont d.radial u continuous_snd) continuous_const
  apply l.inter
  change IsClosed {q : ℂ × Six | ∀ a : V, d.decodeMap (vecMulVec (adapt r a (step r.y v q.1))
    (step r.y v q.1)) q.2 = 0}
  rw [Set.ofPred_forall]
  apply isClosed_iInter
  intro a
  exact isClosed_eq (bilinear_cont d.decodeMap (((adapt_cont r a).comp u).matrix_vecMulVec u)
    continuous_snd) continuous_const

theorem detect_near (v : V) : ∀ᶠ t in 𝓝 (0 : ℂ), d.Detect (step r.y v t) := by
  have h (x) (a : d.condition (step r.y v 0) x) : x = 0 := by
    rw [step_zero] at a
    apply d.detect_here x a.1
    intro z k
    have j := a.2 z
    rw [adapt_here k] at j
    exact j
  have l (t : ℂ) (x : Six) (c : ℂ) (a : d.condition (step r.y v t) x) :
      d.condition (step r.y v t) (c • x) :=
    ⟨by rw [map_smul,a.1,smul_zero],fun z => by rw [map_smul,a.2 z,smul_zero]⟩
  filter_upwards [Extn.avoid_near (fun t => d.condition (step r.y v t))
    (d.closed_condition v) l h] with t k
  intro x u a
  exact k x ⟨u,fun z => a _ (adapt_mem r z _)⟩

end Chart

end Rank41.Ten

#print axioms Rank41.Ten.Chart.detect_near
