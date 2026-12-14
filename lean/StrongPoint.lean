import ResidualZero
import SelectPair
import FreeColumn

/-! # Every silent read belongs to the selected pencil -/

noncomputable section
namespace Rank41.Pencil
open Module Matrix Rank41.Incidence

open CoefficientRankSum RectangularCompletion


variable {ι : Type} [Fintype ι] {F : Square ℂ ι} {A N : LabelRead} {x y : V}

theorem Point.covers (p : Point F A N x y)
    (ha : 3 ≤ (entries A).rank) (hn : 3 ≤ (entries N).rank)
    (M : Mat4) (h : A M = 0) (g : N M = 0) : Respects F (vecMulVec x y) M := by
  intro k hk
  obtain ⟨d,e,t⟩ := p.col
  let L := F.left k
  let a := evalCol L y d
  let b := evalCol L y e
  let C := L - a • A - b • N
  have s : Generated F A N C x y := by
    refine ⟨k,hk,?_⟩
    intro B h₁ h₂
    simp [C,L,h₁,h₂]
  have z (w : V) : C (vecMulVec w y) = 0 := by
    let u := evalCol A y
    let v := evalCol N y
    let m := w - u w • d - v w • e
    have e1 : u m = 0 := by
      simp only [m,u,map_sub,map_smul,t.ad,t.ae,smul_eq_mul,mul_one,mul_zero,sub_self]
    have e2 : v m = 0 := by
      simp only [m,v,map_sub,map_smul,t.ne,t.nd,smul_eq_mul,mul_one,mul_zero,sub_zero,sub_self]
    have e3 : evalCol L y m = 0 :=
      p.fiber (C := L) ⟨k,hk,fun _ _ _ => rfl⟩ e1 e2
    rw [show m = _ - _ from rfl,map_sub,map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at e3
    change L (vecMulVec w y) - a * u w - b * v w = 0
    rw [mul_comm a,mul_comm b]
    exact e3
  have cz := (p.residual s z).zero p.toChart ha hn
  have eq : C M = 0 := by rw [cz,LinearMap.zero_apply]
  simpa [C,L,h,g] using eq

theorem choose_strong (F : Square ℂ ι) (h : Correct F) (size : Fintype.card ι ≤ 40) :
    ∃ i j x y d e c, GeneralPoint F i j x y d e c ∧ FreeAt F y ∧
      Full (evalRow (F.left i) x) (evalRow (F.left j) x) ∧
      ∀ M, F.left i M = 0 → F.left j M = 0 → Respects F (vecMulVec x y) M := by
  obtain ⟨i,j,r⟩ := select_pair F h size
  obtain ⟨A,N,p,hn,s⟩ := nice_pair (U := F.left i) (W := F.left j) r
  obtain ⟨x,y,fr⟩ := nice_chart p
  obtain ⟨_,_,g₀⟩ := maximize_chart F fr
  obtain ⟨u,v,g,free⟩ := g₀.free
  have q := g.toChart.transfer s
  obtain ⟨d,e,c,f⟩ := q.frame
  have all (M) (a : F.left i M = 0) (b : F.left j M = 0) : Respects F (vecMulVec u v) M := by
    obtain ⟨a',b'⟩ := (s M).mpr ⟨a,b⟩
    exact g.covers p.high hn M a' b'
  exact ⟨i,j,u,v,d,e,c,⟨f,g.detects,fun _ _ => all _⟩,free,q.row,all⟩

end Rank41.Pencil

#print axioms Rank41.Pencil.choose_strong
