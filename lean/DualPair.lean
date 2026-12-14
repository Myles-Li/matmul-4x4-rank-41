import TwoMap
import NicePair

/-! # Open conditions for two independent evaluations -/

noncomputable section
namespace Rank41.Pencil
open Module Matrix Rank41.Incidence

open CoefficientRankSum RectangularCompletion


open Filter Topology

abbrev Form := V →ₗ[ℂ] ℂ

structure Dual (f g : Form) (d e : V) : Prop where
  ad : f d = 1
  nd : g d = 0
  ae : f e = 0
  ne : g e = 1

def Full (f g : Form) : Prop := ∃ d e, Dual f g d e

variable {f g : Form} {d e : V}

theorem Dual.onto (p : Dual f g d e) : Function.Surjective (f.prod g) := by
  rintro ⟨a,b⟩
  refine ⟨a • d + b • e,?_⟩
  simp [p.ad,p.ae,p.nd,p.ne]

theorem full_of_surj (h : Function.Surjective (f.prod g)) : Full f g := by
  obtain ⟨u,hu⟩ := h (1,0)
  obtain ⟨v,hv⟩ := h (0,1)
  exact ⟨u,v,congrArg Prod.fst hu,congrArg Prod.snd hu,congrArg Prod.fst hv,
    congrArg Prod.snd hv⟩

theorem full_of_minor (h : f d * g e - f e * g d ≠ 0) : Full f g := by
  let c := f d * g e - f e * g d
  refine ⟨c⁻¹ • (g e • d - g d • e),c⁻¹ • (f d • e - f e • d),?_,?_,?_,?_⟩
  all_goals simp only [map_smul,map_sub,smul_eq_mul]
  · rw [mul_comm (g e),mul_comm (g d),inv_mul_cancel₀ h]
  · rw [mul_comm (g e),sub_self,mul_zero]
  · rw [mul_comm (f e),sub_self,mul_zero]
  · exact inv_mul_cancel₀ h

theorem Full.along {F G : ℂ → Form} (p : Full (F 0) (G 0))
    (cf : ∀ w, Continuous fun t => F t w) (cg : ∀ w, Continuous fun t => G t w) :
    ∀ᶠ t in 𝓝 (0 : ℂ), Full (F t) (G t) := by
  obtain ⟨a,b,r⟩ := p
  have c := ((cf a).mul (cg b)).sub ((cf b).mul (cg a))
  have n : F 0 a * G 0 b - F 0 b * G 0 a ≠ 0 := by simp [r.ad,r.nd,r.ae,r.ne]
  filter_upwards [c.continuousAt.eventually_ne n] with t ht using full_of_minor ht

theorem Full.transfer {p q : Form} (h : Full f g)
    (same : ∀ w, (f w = 0 ∧ g w = 0) ↔ (p w = 0 ∧ q w = 0)) : Full p q := by
  obtain ⟨a,b,d⟩ := h
  have eq : LinearMap.ker (f.prod g) = LinearMap.ker (p.prod q) := by
    ext w
    simpa [LinearMap.mem_ker,Prod.mk_eq_zero] using same w
  have t := (f.prod g).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr d.onto,finrank_top,eq] at t
  apply full_of_surj
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  exact Nat.add_right_cancel ((p.prod q).finrank_range_add_finrank_ker.trans t.symm)

variable {A N : LabelRead} {x y : V}

theorem col_tests (r : Tests (entries A *ᵥ y) (entries N *ᵥ y) d e) :
    Dual (evalCol A y) (evalCol N y) d e := by
  constructor <;> rw [evalCol_apply,read_outer]
  exact r.ad
  exact r.nd
  exact r.ae
  exact r.ne

theorem row_tests (r : Tests ((entries A).transpose *ᵥ x) ((entries N).transpose *ᵥ x) d e) :
    Dual (evalRow A x) (evalRow N x) d e := by
  constructor <;> rw [evalRow_apply,read_outer',dotProduct_comm]
  exact r.ad
  exact r.nd
  exact r.ae
  exact r.ne

structure Chart (A N : LabelRead) (x y : V) : Prop where
  ax : A (vecMulVec x y) = 0
  nx : N (vecMulVec x y) = 0
  col : Full (evalCol A y) (evalCol N y)
  row : Full (evalRow A x) (evalRow N x)

theorem Chart.transfer {U W : LabelRead} (g : Chart A N x y) (s : Same A N U W) :
    Chart U W x y :=
  ⟨((s _).mp ⟨g.ax,g.nx⟩).1,((s _).mp ⟨g.ax,g.nx⟩).2,
    g.col.transfer (fun _ => s _),g.row.transfer (fun _ => s _)⟩

theorem Chart.frame (p : Chart A N x y) : ∃ d e c, Frame A N x y d e c := by
  obtain ⟨a,b,r⟩ := p.col
  obtain ⟨u,v,t⟩ := p.row
  exact ⟨a,b,u,p.ax,p.nx,r.ad,r.nd,r.ae,r.ne,t.ad.trans_ne one_ne_zero⟩

end Rank41.Pencil

#print axioms Rank41.Pencil.Full.transfer
#print axioms Rank41.Pencil.Chart.transfer
#print axioms Rank41.Pencil.Chart.frame
