import ExtnIndependent

/-! # Quadratic tensors and contraction on a six-dimensional panel -/

noncomputable section
namespace Rank41.Extn
open Module Matrix Rank41.Incidence Radial Motion Pencil Filter
variable {n : ℕ} (r : Radial n)

abbrev Quad := Form →ₗ[ℂ] T

def Sym (Q : Quad) := ∀ l m : Form, l (Q m) = m (Q l)

def symmetric : Submodule ℂ Quad where
  carrier := {Q | Sym Q}
  zero_mem' _ _ := by simp
  add_mem' {Q W} h k l m := by
    simp only [LinearMap.add_apply,map_add,h l m,k l m]
  smul_mem' t Q h l m := by simp only [LinearMap.smul_apply,map_smul,h l m]

def blend (x : T) : T →ₗ[ℂ] Quad where
  toFun y := (LinearMap.applyₗ x).smulRight y + (LinearMap.applyₗ y).smulRight x
  map_add' y z := by
    apply LinearMap.ext
    intro l
    change l x • (y+z) + l (y+z) • x = (l x • y + l y • x) + (l x • z + l z • x)
    rw [smul_add,map_add,add_smul]
    abel
  map_smul' c y := by
    apply LinearMap.ext
    intro l
    change l x • c • y + l (c • y) • x = c • (l x • y + l y • x)
    rw [smul_comm,map_smul,smul_add,smul_assoc]

theorem blend_apply (x y : T) (l : Form) : blend x y l = l x • y + l y • x := rfl

theorem sym_blend (x y : T) : Sym (blend x y) := by
  intro l m
  simp only [blend_apply,map_add,map_smul,smul_eq_mul]
  ring

theorem blend_comm (x y : T) : blend x y = blend y x := LinearMap.ext fun l => add_comm _ _

abbrev bas := Module.finBasis ℂ T

def contract {Z : Type} [AddCommMonoid Z] (Q : Quad) (f : T → T → Z) :=
  ∑ i, f (bas i) (Q (bas.coord i))

theorem contract_congr {Z : Type} [AddCommMonoid Z] {Q : Quad} {f g : T → T → Z}
    (h : ∀ x y, f x y = g x y) : contract Q f = contract Q g :=
  congrArg _ (funext fun x => funext fun y => h x y)

theorem contract_add {Z : Type} [AddCommMonoid Z] (Q : Quad) (f g : T → T → Z) :
    contract Q (fun x y => f x y + g x y) = contract Q f + contract Q g :=
  Finset.sum_add_distrib

theorem contract_smul {Z : Type} [AddCommMonoid Z] [Module ℂ Z] (Q : Quad)
    (l : Form) (A : T →ₗ[ℂ] Z) :
    contract Q (fun x y => l x • A y) = A (Q l) := by
  have h : ∑ i, l (bas i) • bas.coord i = l := by
    apply LinearMap.ext
    intro x
    have e := congrArg l (bas.sum_repr x)
    simp only [map_sum,map_smul,smul_eq_mul] at e
    simp only [LinearMap.sum_apply,LinearMap.smul_apply,Module.Basis.coord_apply,
      smul_eq_mul,mul_comm (l (bas _))]
    exact e
  unfold contract
  simp only [← map_smul,← map_sum,h]

theorem contract_right {Z : Type} [AddCommMonoid Z] [Module ℂ Z] {Q : Quad}
    (h : Sym Q) (l : Form) (A : T →ₗ[ℂ] Z) :
    contract Q (fun x y => l y • A x) = A (Q l) := by
  unfold contract
  have e := congrArg A (bas.sum_repr (Q l))
  simp only [map_sum,map_smul] at e
  simp only [h l,Module.Basis.coord_apply]
  exact e

theorem contract_mul (Q : Quad) (l m : Form) :
    contract Q (fun x y => l x * m y) = m (Q l) := contract_smul Q l m

def sumQuad (a : Fin n → Form) : Quad →ₗ[ℂ] Words n :=
  LinearMap.pi fun i => (a i).comp (LinearMap.applyₗ (a i))

theorem sumQuad_apply (a : Fin n → Form) (Q : Quad) (i : Fin n) :
    sumQuad a Q i = (a i) (Q (a i)) := rfl

theorem sumQuad_blend (a : Fin n → Form) (x y : T) (i : Fin n) :
    sumQuad a (blend x y) i = 2 * (a i x * a i y) := by
  rw [sumQuad_apply,blend_apply,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  ring

def relations (a : Fin n → Form) : Submodule ℂ Quad := symmetric ⊓ LinearMap.ker (sumQuad a)

def reads (b : V) (i : Fin n) : Form := (r.F.left i).comp (r.panel b)

theorem reads_apply (b : V) (i : Fin n) (x : T) : reads r b i x = r.F.left i (r.panel b x) := rfl

end Rank41.Extn

#print axioms Rank41.Extn.contract_smul
#print axioms Rank41.Extn.contract_right
