import ExtraAngularAll

/-! # A motion test for an exceptional quadratic -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter

open Poles
variable {r : Radial 40} {s : Split r} {b : V} {B : r.pairSpace} {J : Finset (Fin 40)}


open Minor

theorem weighted_output (Q : Extn.Quad) :
    contract Q (fun x y => heat r b B x y) = out r.F (weighted r b B Q) := by
  change ∑ j, out r.F (r.scale (r.panel b (Q (bas.coord j)))
    (r.shot b B (bas j))) = _
  rw [← map_sum]
  apply congrArg (out r.F)
  funext i
  rw [Finset.sum_apply,weighted_apply,mul_comm]
  let l := reads r b i
  have e : (∑ j, l (bas j) * l (Q (bas.coord j))) = l (Q l) := contract_mul Q l l
  rw [← show _ = reads r b i (Q (reads r b i)) from e,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [scale_apply,shot_apply,send_apply]
  unfold l
  rw [reads_apply,reads_apply]
  ring

namespace Double
variable (q : Double s b B) {c : V} {C : r.pairSpace}
include q

theorem detect {Q : Extn.Quad} (h : Q ∈ outsideQuads s b)
    (e : r.slice b C + r.slice c B = 0)
    (fit : out r.F (weighted r b C Q) + s.K c (Q q.channel).1 =
      s.β (variation r b c B C (Q q.channel)) • s.K b q.x.1)
    (i : Fin 4) : vecMul c (s.H b B (Q (coord i))) = 0 := by
  let f := s.β.comp (variation r b c B C)
  let R := (atRow b).comp (s.body.comp (variation r b c B C))
  let H := (atRow c).comp (s.H b B)
  have v : Extn.Sym Q := blends_sym ⊤ (in_panel Q h.1)
  have g := q.pt.g
  have k := start_on g e
  apply motion_general (f := f) (l := q.channel) (u := q.x) q.unit (s.K b q.x.1)
    (s.K c) (q.pt.ready c) R H (fun x y => heat r b C x y) (heat_swap _ _ _) _ v _ i
  · intro x y
    have t := energy_variation r b c B C x y
    rw [energy_apply,field_apply,r.read_panel (k _),s.act g (k _),q.reaction,
      s.act g (r.shot_simult g q.m ⟨y,rfl⟩)] at t
    exact t
  rw [weighted_output]
  exact fit

end Double

end Rank41.Extra

#print axioms Rank41.Extra.Double.detect
