import ExtraEnd

/-! # First variations at a zero of the extra coefficient -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter

open Poles
variable {r : Radial 40} {s : Split r} {b : V} {B : r.pairSpace} {J : Finset (Fin 40)}


open Minor
variable {Q : Extn.Quad} {c : V} {C : r.pairSpace}

theorem start_on (g : r.Covered) (e : r.slice b C + r.slice c B = 0) (x : T) :
    variation r b c B C x ∈ r.simult := by
  have h : vecMul b C.val + vecMul c B.val = 0 :=
    congrArg (fun w : r.E => w.val.1) e
  have k : vecMul b (r.mate C) + vecMul c (r.mate B) = 0 :=
    congrArg (fun w : r.E => w.val.2) e
  have a := r.pair_rows (r.mate_eq B)
  have d := r.pair_rows (r.mate_eq C)
  change send r.F (r.panel b x) C.val + send r.F (r.surface c x.1) B.val ∈ r.simult
  rw [Submodule.mem_inf]
  constructor
  · rw [r.memS,map_add,recover _ r.correct,recover _ r.correct,
      r.panel_mul _ _ _ d.1,r.surface_mul _ _ _ a.1,← vecMulVec_add,h,vecMulVec_zero]
    exact ⟨rfl,fun i hi => by rw [Pi.add_apply,send_apply,send_apply,
      r.panel_off g _ _ _ (r.silent _ hi),r.surface_off g _ _ _ (r.silent _ hi),
      zero_mul,zero_mul,add_zero]⟩
  rw [LinearMap.mem_ker,map_add,r.exchange_pair (r.mate_eq C) _ (r.panel_off g _ _),
    r.exchange_pair (r.mate_eq B) _ (r.surface_off g _ _),
    r.panel_mul _ _ _ d.2,r.surface_mul _ _ _ a.2,← vecMulVec_add,k,vecMulVec_zero]

theorem full_fit (g : r.Covered) (h : sumQuad (sample r b) Q = 0) :
    Extn.Fits r b C Q := by
  intro i _
  by_cases hi : i ∈ r.I
  · exact r.panel_off g _ _ i (r.silent i hi)
  let t := (r.F.left i r.X)⁻¹
  have nt : t ≠ 0 := inv_ne_zero (r.active_nonzero i hi)
  have e : sample r b i = t • reads r b i := rfl
  have z := congrFun h i
  rw [sumQuad_apply,e,LinearMap.smul_apply,map_smul,map_smul,Pi.zero_apply] at z
  exact (smul_eq_zero.mp ((smul_eq_zero.mp z).resolve_left nt)).resolve_left nt

theorem choose_form (L : Operator) (k : Small L) :
    ∃ (l : Extn.Form) (u : T) (M : Mat4), l u = 1 ∧ ∀ x : T, L x.1 = l x • M := by
  obtain ⟨f,N,t⟩ := k
  by_cases h : f = 0
  · exact ⟨side,Extn.radial 1 0,0,rfl,fun x => by rw [t,h,LinearMap.zero_apply,zero_smul,smul_zero]⟩
  obtain ⟨x,nx⟩ : ∃ x, f x ≠ 0 := by by_contra! no; exact h (LinearMap.ext no)
  exact ⟨f.comp head,((f x)⁻¹ • x,0,0),N,
    by change f ((f x)⁻¹ • x) = 1; rw [map_smul,smul_eq_mul,inv_mul_cancel₀ nx],fun x => t _⟩

theorem Split.flat (s : Split r) (g : r.Covered) (m : B ∈ r.onPlane b)
    (z : s.coefficient b B = 0) {l : Extn.Form} {u : T} {M : Mat4} (one : l u = 1)
    (law : ∀ x : T, s.K b x.1 = l x • M)
    (k : ∀ x, variation r b c B C x ∈ r.simult)
    (q : Extn.Sym Q) (fit : Extn.Fits r b C Q)
    (cost : l (Q l) = 0) (i : Fin 4) :
    vecMul c (s.H b B (Q (coord i))) = 0 := by
  let f := s.β.comp (variation r b c B C)
  let R := (atRow b).comp (s.body.comp (variation r b c B C))
  let H := (atRow c).comp (s.H b B)
  apply motion_row (f := f) one M 0 (show Small 0 from ⟨0,0,fun _ => (smul_zero _).symm⟩) R H
    (fun x y => heat r b C x y) (heat_swap _ _ _) _ q (heat_contract _ _ _ fit) cost i
  intro x y
  have e := energy_variation r b c B C x y
  rw [energy_apply,field_apply,r.read_panel (k _),s.act g (k _),law,
    s.act g (r.shot_simult g m ⟨y,rfl⟩),show s.β (r.shot b B y) = 0 from LinearMap.congr_fun z y,
    zero_smul] at e
  rw [LinearMap.zero_apply,smul_zero]
  exact e

end Rank41.Extra

#print axioms Rank41.Extra.start_on
#print axioms Rank41.Extra.Split.flat
