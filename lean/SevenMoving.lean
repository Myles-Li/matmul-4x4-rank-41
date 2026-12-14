import SevenHere
import SevenAdapt

/-! # Persistence of the detecting property -/

noncomputable section
namespace Rank41.Seven
open Module Matrix Rank41.Incidence Rank41.Radial
open Pencil Restriction Twv

variable {C : Submodule ℂ (End ℂ V)} {y : V}

variable {r : Radial 40} {m : Model C y}

namespace Presentation
variable (p : Presentation r m)

open Filter Topology
open scoped Matrix.Norms.Elementwise

def condition (b : V) (x : V) :=
  b ⬝ᵥ x = 0 ∧ ∀ a : V, p.bil (vecMulVec (adapt r a b) b) x = 0

theorem closed (v : V) :
    IsClosed {q : ℂ × V | p.condition (step r.y v q.1) q.2} := by
  have u : Continuous (fun q : ℂ × V => step r.y v q.1) := (cont_step r.y v).comp continuous_fst
  have l : IsClosed {q : ℂ × V | step r.y v q.1 ⬝ᵥ q.2 = 0} :=
    isClosed_eq (bilinear_cont (dotProductBilin ℂ ℂ) u continuous_snd) continuous_const
  apply l.inter
  change IsClosed {q : ℂ × V | ∀ a : V, p.bil (vecMulVec (adapt r a (step r.y v q.1))
    (step r.y v q.1)) q.2 = 0}
  rw [Set.ofPred_forall]
  apply isClosed_iInter
  intro a
  exact isClosed_eq (bilinear_cont p.bil (((adapt_cont r a).comp u).matrix_vecMulVec u)
    continuous_snd) continuous_const

theorem near (m : Model C r.y) (p : Presentation r m) (d : p.detects r.y) (v : V) :
    ∀ᶠ t in 𝓝 (0 : ℂ), p.detects (step r.y v t) := by
  have h (x) (a : p.condition (step r.y v 0) x) : x = 0 := by
    rw [step_zero] at a
    apply d x a.1
    intro z k
    have j := a.2 z
    rw [adapt_here k] at j
    exact j
  have l (t : ℂ) (x : V) (c : ℂ) (a : p.condition (step r.y v t) x) :
      p.condition (step r.y v t) (c • x) :=
    ⟨by rw [dotProduct_smul,a.1,smul_zero],fun z => by rw [map_smul,a.2 z,smul_zero]⟩
  filter_upwards [Extn.avoid_near (fun t => p.condition (step r.y v t)) (p.closed v) l h] with t k
  intro x u a
  exact k x ⟨u,fun z => a _ (adapt_mem r z _)⟩

end Presentation

end Rank41.Seven

#print axioms Rank41.Seven.Presentation.near
