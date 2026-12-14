import ExtraPlanes

/-! # The two four-component projections of the panel -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter

open Poles
variable {r : Radial 40} {s : Split r} {b : V} {B : r.pairSpace} {J : Finset (Fin 40)}


open Minor

def rim (r : Radial 40) (b : V) : T →ₗ[ℂ] V :=
  (side.smulRight r.x + cross.smulRight r.p) -
    ((evalCol r.A b).comp head).smulRight r.d - ((evalCol r.N b).comp head).smulRight r.e

theorem rim_eq (x : T) :
    r.panel b x = vecMulVec (rim r b x) r.y + vecMulVec x.1 b := by
  change r.panel b x = vecMulVec (x.2.1 • r.x + x.2.2 • r.p -
    r.A (vecMulVec x.1 b) • r.d - r.N (vecMulVec x.1 b) • r.e) r.y + _
  rw [panel_apply,surface_apply,adjust_eq,sub_vecMulVec,sub_vecMulVec,add_vecMulVec,
    smul_vecMulVec,smul_vecMulVec,smul_vecMulVec,smul_vecMulVec]
  unfold X P
  abel

theorem panel_cut (x : T) : r.A (r.panel b x) = 0 ∧ r.N (r.panel b x) = 0 := by
  rw [panel_apply,map_add,map_add,map_add,map_add,map_smul,map_smul,map_smul,map_smul,
    surface_apply,r.adjust_A,r.adjust_N,show r.A r.X = 0 from r.g.ax,
    show r.N r.X = 0 from r.g.nx,show r.A r.P = 0 from r.pure.ap,
    show r.N r.P = 0 from r.pure.np]
  simp

theorem radial_in (r : Radial 40) (b v : V) :
    ∃ x, r.panel b x = r.surface r.y v := by
  obtain ⟨i,j,k,l,e⟩ := r.span4 v
  refine ⟨Extn.radial i j,?_⟩
  rw [panel_apply,Extn.radial]
  simp only [map_zero,zero_add]
  rw [← e,surface_apply,add_vecMulVec,add_vecMulVec,add_vecMulVec,
    smul_vecMulVec,smul_vecMulVec,smul_vecMulVec,smul_vecMulVec]
  simp [adjust_eq,X,P,r.g.ax,r.g.nx,r.g.ad,r.g.nd,r.g.ae,r.g.ne,r.pure.ap,r.pure.np,A,N]
  abel

def tiltPanel (r : Radial 40) (b u v : V) :=
  ((colOuter u).comp (rim r b)) + ((colOuter v).comp head)

theorem tilt_eq (x : T) (u v : V) :
    tiltPanel r b u v x = vecMulVec (rim r b x) u + vecMulVec x.1 v := rfl

end Rank41.Extra

#print axioms Rank41.Extra.rim_eq
#print axioms Rank41.Extra.radial_in
