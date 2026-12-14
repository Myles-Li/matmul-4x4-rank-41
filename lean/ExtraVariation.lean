import ExtraAngular

/-! # Contractions on the physical part of a moving shot -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter

variable {n : ℕ} {r : Radial n} {b : V} {B : r.pairSpace} {w : Words n}


namespace Split
variable (s : Split r) {c : V} {C : r.pairSpace} {Q : Quad}

theorem derivative (g : r.Covered) (h : s.Ready) (m : B ∈ r.onPlane b)
    (nf : s.coefficient b B ≠ 0)
    (k : ∀ x, variation r b c B C x ∈ r.simult)
    (q : Extn.Sym Q) (fit : Extn.Fits r b C Q)
    (l : s.coefficient b B (Q (s.coefficient b B)) = 0) (i : Fin 4) :
    vecMul c (s.H b B (Q (coord i))) = 0 := by
  let a := s.coefficient b B
  obtain ⟨u,one⟩ : ∃ u, a u = 1 := by
    obtain ⟨t,nt⟩ : ∃ t, a t ≠ 0 := by by_contra! no; exact nf (LinearMap.ext no)
    exact ⟨(a t)⁻¹ • t,by rw [map_smul,smul_eq_mul,inv_mul_cancel₀ nt]⟩
  let f := s.β.comp (variation r b c B C)
  let R := (atRow b).comp (s.body.comp (variation r b c B C))
  let H := (atRow c).comp (s.H b B)
  have p (y : T) : s.K b y.1 = a y • s.K b u.1 := by
    have p := s.tied g h m y u
    rw [show s.coefficient b B u = 1 from one,one_smul] at p
    exact p
  apply motion_row (f := f) one (s.K b u.1) (s.K c) (h c) R H
    (fun x y => heat r b C x y) (heat_swap _ _ _) _ q (heat_contract _ _ _ fit) l i
  intro x y
  have e := energy_variation r b c B C x y
  rw [energy_apply,field_apply,r.read_panel (k _),s.act g (k _),p,
    s.act g (r.shot_simult g m ⟨y,rfl⟩)] at e
  exact e

theorem cost_zero (g : r.Covered) (h : s.Ready) (m : B ∈ r.onPlane b)
    (nf : s.coefficient b B ≠ 0) (nz : s.K b ≠ 0) (fit : Extn.Fits r b B Q) :
    s.coefficient b B (Q (s.coefficient b B)) = 0 := by
  obtain ⟨M,e⟩ := (s.tied g h m).outer nf
  have ne : M ≠ 0 := by
    intro z
    apply nz
    apply LinearMap.ext
    intro x
    exact (e (x,0,0)).trans (by rw [z,smul_zero]; rfl)
  have z := heat_contract _ _ _ fit
  let a := s.coefficient b B
  have t (x y) : heat r b B x y = a x • a.smulRight M y := by
    rw [s.heat_value g h m,e]
    rfl
  rw [contract_congr t,contract_smul,LinearMap.smulRight_apply] at z
  exact (smul_eq_zero.mp z).resolve_right ne

end Split

end Rank41.Extra

#print axioms Rank41.Extra.Split.derivative
#print axioms Rank41.Extra.Split.cost_zero
