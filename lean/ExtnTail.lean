import ExtnQuad

/-! # No quadratic supported on the radial two-space -/

noncomputable section
namespace Rank41.Extn
open Module Matrix Rank41.Incidence Radial Motion Pencil Filter
variable {n : ℕ} (r : Radial n)

def radial (a b : ℂ) : T := (0,a,b)

abbrev side : Form := (LinearMap.fst ℂ ℂ ℂ).comp tail
abbrev cross : Form := (LinearMap.snd ℂ ℂ ℂ).comp tail

theorem radial_apply (l : Form) (a b : ℂ) :
    l (radial a b) = a * l (radial 1 0) + b * l (radial 0 1) := by
  have e : radial a b = a • radial 1 0 + b • radial 0 1 := by
    apply Prod.ext
    · exact (show (0 : V) = a • (0 : V) + b • (0 : V) by simp)
    exact Prod.ext (show a = a*1+b*0 by ring) (show b = a*0+b*1 by ring)
  rw [e,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]

theorem tail_sym {Q : Quad} (h : Sym Q) (z : ∀ i, Q (coord i) = 0) (l : Form) :
    Q l = radial (side (Q l)) (cross (Q l)) := by
  refine Prod.ext ?_ rfl
  funext i
  exact (show coord i (Q l) = 0 by rw [h,z,map_zero])

theorem tail_expansion {Q : Quad} (h : Sym Q) (z : ∀ i, Q (coord i) = 0) (l : Form) :
    l (Q l) = side (Q side) * (l (radial 1 0))^2 +
      2 * side (Q cross) * l (radial 1 0) * l (radial 0 1) +
      cross (Q cross) * (l (radial 0 1))^2 := by
  have e (k : Form) : k (Q l) =
      side (Q k) * l (radial 1 0) + cross (Q k) * l (radial 0 1) :=
    (h k l).trans ((congrArg l (tail_sym h z k)).trans (radial_apply _ _ _))
  rw [e l,e side,e cross,h cross side]
  ring

variable {r} {b : V} {B : r.pairSpace}

theorem radial_real (r : Radial n) (b : V) (B : r.pairSpace) (a c : ℂ) :
    r.shot b B (radial a c) ∈ r.realWords := by
  apply (Submodule.Quotient.mk_eq_zero _).mp
  change r.realWords.mkQ _ = 0
  rw [r.shot_family]
  exact map_zero _

theorem physical_test (g : r.Covered) (p : r.Normal b)
    {w : Words n} (m : w ∈ r.realWords) (nw : w ≠ 0)
    {x : T} (z : ∀ i, reads r b i x * w i = 0) : x = 0 := by
  obtain ⟨B,yB,rfl⟩ := r.in_real.mp m
  apply r.faithful p yB (fun h => nw (by rw [h,map_zero]))
  funext i
  rw [send_apply,Pi.zero_apply]
  by_cases h : r.F.left i r.X = 0
  · rw [r.panel_off g b x i h,zero_mul]
  have u := z i
  rw [send_apply,reads_apply,mul_left_comm] at u
  exact (mul_eq_zero.mp u).resolve_left h

theorem radial_test (g : r.Covered) (p : r.Normal b) (nB : B ≠ 0)
    (a c d e : ℂ) (nz : a ≠ 0 ∨ c ≠ 0)
    (z : ∀ i, r.F.right i B.val ≠ 0 →
      reads r b i (radial a c) * reads r b i (radial d e) = 0) :
    d = 0 ∧ e = 0 := by
  have h : r.shot b B (radial a c) ≠ 0 := by
    intro h
    have t := r.faithful p (r.pair_le B.property) (fun h => nB (Subtype.ext h)) h
    rcases nz with n|n
    · exact n (congrArg side t)
    exact n (congrArg cross t)
  have e0 : radial d e = 0 := by
    apply physical_test g p (radial_real r b B a c) h
    intro i
    rw [shot_apply,send_apply,← reads_apply,← mul_assoc,mul_comm (reads _ _ _ (radial d e))]
    by_cases v : r.F.right i B.val = 0
    · rw [v,mul_zero]
    rw [z i v,zero_mul]
  exact ⟨congrArg side e0,congrArg cross e0⟩

def Fits (r : Radial n) (b : V) (B : r.pairSpace) (Q : Quad) :=
  ∀ i, r.F.right i B.val ≠ 0 → reads r b i (Q (reads r b i)) = 0

theorem tail_zero (g : r.Covered) (p : r.Normal b) (nB : B ≠ 0)
    {Q : Quad} (h : Sym Q) (m : Fits r b B Q) (z : ∀ i, Q (coord i) = 0) :
    Q = 0 := by
  let A := side (Q side)
  let C := side (Q cross)
  let D := cross (Q cross)
  have eq (i) (n : r.F.right i B.val ≠ 0) := (tail_expansion h z (reads r b i)).symm.trans (m i n)
  have za : A = 0 := by
    by_contra nz
    obtain ⟨u,hu⟩ := IsAlgClosed.exists_pow_nat_eq (C^2-A*D) (show 0 < 2 by decide)
    apply nz
    refine (radial_test g p nB A (C+u) A (C-u) (.inl nz) ?_).1
    intro i ni
    rw [radial_apply (b := C+u),radial_apply (b := C-u)]
    have e : A * (reads r b i (radial 1 0))^2 +
      2 * C * reads r b i (radial 1 0) * reads r b i (radial 0 1) +
      D * (reads r b i (radial 0 1))^2 = 0 := eq i ni
    linear_combination A * e - (reads r b i (radial 0 1))^2 * hu
  have cd : 2*C = 0 ∧ D = 0 := by
    apply radial_test g p nB 0 1 _ _ (.inr one_ne_zero)
    intro i ni
    rw [radial_apply (a := 2*C)]
    have e := eq i ni
    rw [show side (Q side) = 0 from za,zero_mul,zero_add] at e
    unfold C D
    linear_combination e
  have zc : side (Q cross) = 0 := (mul_eq_zero.mp cd.1).resolve_left two_ne_zero
  have s : Q side = 0 := by rw [tail_sym h z side,h cross side,zc,show side (Q side) = 0 from za]; rfl
  have k : Q cross = 0 := by rw [tail_sym h z cross,zc,show cross (Q cross) = 0 from cd.2]; rfl
  apply LinearMap.ext
  intro l
  rw [tail_sym h z l,h side l,h cross l,s,k,map_zero]
  rfl

end Rank41.Extn

#print axioms Rank41.Extn.tail_zero
