import ExtraGaugeChoice

/-! # The panel as the common kernel of two forms -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter

open Poles
variable {r : Radial 40} {s : Split r} {b : V} {B : r.pairSpace} {J : Finset (Fin 40)}


open Minor
namespace Turn

variable {F : Square ℂ (Fin 40)} {k : Key} {y : V} {Q : Tensor}

theorem panel_of_sym {Z : Extn.Quad} (h : Extn.Sym Z) : Z ∈ panelSpace := by
  have e : ∑ i, blend (bas i) (Z (bas.coord i)) = (2 : ℂ) • Z := by
    apply LinearMap.ext
    intro l
    rw [LinearMap.sum_apply,LinearMap.smul_apply]
    change contract Z (fun x y => blend x y l) = (2 : ℂ) • Z l
    have a := contract_smul Z l (LinearMap.id : T →ₗ[ℂ] T)
    have d := contract_right h l (LinearMap.id : T →ₗ[ℂ] T)
    rw [contract_congr (fun x y => blend_apply x y l),contract_add,two_smul]
    exact congrArg₂ (· + ·) a d
  apply (Submodule.smul_mem_iff _ (two_ne_zero (α := ℂ))).mp
  rw [← e]
  exact Submodule.sum_mem _ (fun i _ => panel_mem _ _)

def inclusion (r : Radial 40) (b : V) := (rim r b).prod head

theorem in_dual (M : Mat4 →ₗ[ℂ] ℂ) :
    (dual r.y b M).comp (inclusion r b) = M.comp (r.panel b) := by
  apply LinearMap.ext
  intro x
  rw [LinearMap.comp_apply,dual_at,LinearMap.comp_apply,rim_eq,map_add]
  rfl

theorem in_inj (p : r.Normal b) : Function.Injective (inclusion r b) :=
  fun _ _ h => pair_ext p (congrArg Prod.fst h) (congrArg Prod.snd h)

def key (s : Split r) : Key := (r.i,r.j,s.restᶜ)

theorem in_range {x : U} (m : dual r.y b r.A x = 0) (n : dual r.y b r.N x = 0) :
    x ∈ LinearMap.range (inclusion r b) := by
  obtain ⟨a,d,u,v,h⟩ := r.span4 x.1
  rw [dual_at,← h] at m n
  simp only [add_vecMulVec,smul_vecMulVec,map_add,map_smul,smul_eq_mul,
    show r.A (vecMulVec r.x r.y) = 0 from r.g.ax,
    show r.N (vecMulVec r.x r.y) = 0 from r.g.nx,
    show r.A (vecMulVec r.p r.y) = 0 from r.pure.ap,
    show r.N (vecMulVec r.p r.y) = 0 from r.pure.np,
    show r.A _ = 1 from r.g.ad,show r.A _ = 0 from r.g.ae,
    show r.N _ = 0 from r.g.nd,show r.N _ = 1 from r.g.ne,
    mul_zero,mul_one,add_zero,zero_add] at m n
  refine ⟨(x.2,a,d),Prod.ext ?_ rfl⟩
  change a • r.x + d • r.p - r.A (vecMulVec x.2 b) • r.d -
    r.N (vecMulVec x.2 b) • r.e = x.1
  rw [← h,eq_neg_of_add_eq_zero_left m,eq_neg_of_add_eq_zero_left n,neg_smul,neg_smul]
  abel

end Turn

end Rank41.Extra

#print axioms Rank41.Extra.Turn.panel_of_sym
#print axioms Rank41.Extra.Turn.in_range
