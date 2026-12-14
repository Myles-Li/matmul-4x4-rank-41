import SelectedChart

/-! # Open conditions preserved under moving either parameter -/

noncomputable section
namespace Rank41.Radial
open Module Matrix Rank41.Incidence
variable {n : ℕ} (r : Radial n)

open Restriction Pencil

open Filter Topology
open scoped Matrix.Norms.Elementwise


structure Accept (v : V) : Prop where
  det : Detects r.F v
  free : FreeAt r.F v
  read : Outside (readImages r.F) v
  reg : Outside (walls r.F) v
  smooth : Smooth r.F v
  ordinary : Ordinary r.F v
  groups : Outside (graphWalls r.F) v
  crosses : Outside (crossWalls r.F) v
  fixed : Outside (fixedWalls r.F) v
  generic : Cub.Generic r.F v

theorem preserves_detection (v : V) :
    ∀ᶠ t in 𝓝 (0 : ℂ), Detects r.F (step r.y v t) := by
  have m := persistent r.F (continuous_const (y := r.x)) (cont_step r.y v)
  rw [step_zero] at m
  filter_upwards [m] with t ht
  intro B hB
  obtain ⟨C,hC,y⟩ := r.g.detects B hB
  exact ht (a := Sum.inr {i | r.F.right i B = 0}) ⟨C,hC,y⟩

theorem Selected.accept {r : Radial 40} (g : r.Selected) (v : V) :
    ∀ᶠ t in 𝓝 (0 : ℂ), r.Accept (step r.y v t) := by
  have h := cont_step r.y v
  have e := step_zero r.y v
  have f : Outside (rowTests r.F) r.y := g.strong.free
  have a : Outside (readImages r.F) r.y := g.read
  filter_upwards [r.preserves_detection v,f.along h e,a.along h e,g.reg.along h e,
    MaximalAt.along g.smooth h e,MaximalAt.along g.ordinary h e,g.groups.along h e,
    g.crosses.along h e,g.fixed.along h e,MaximalAt.along g.generic h e] with t
    D F R G S O H C J T using ⟨D,F,R,G,S,O,H,C,J,T⟩

theorem Selected.here {r : Radial 40} (g : r.Selected) : r.Accept r.y :=
  ⟨r.g.detects,g.strong.free,g.read,g.reg,g.smooth,g.ordinary,g.groups,g.crosses,g.fixed,g.generic⟩

theorem Selected.move_to {r r' : Radial 40} (g : r.Selected)
    (F : r'.F = r.F) (i : r'.i = r.i) (j : r'.j = r.j) (v : r.Accept r'.y)
    (c : Full (evalRow r'.A r'.x) (evalRow r'.N r'.x))
    (z : r'.I = r.I) : r'.Selected := by
  have e : Eligible (entries r'.A) (entries r'.N) := by
    rw [A,N,F,i,j]
    exact g.eligible
  have k : r'.I.card = 2 := by rw [z,g.two]
  have p := v.free
  have a := v.read
  have b := v.reg
  have d := v.smooth
  have l := v.ordinary
  have m := v.groups
  have o := v.crosses
  have u := v.fixed
  have w := v.generic
  rw [← F] at p a b d l m o u w
  exact ⟨⟨⟨⟨c,r'.covers k,p⟩,a,b,d⟩,k,e,l,m,o⟩,u,w⟩

end Rank41.Radial

#print axioms Rank41.Radial.Selected.accept
#print axioms Rank41.Radial.Selected.move_to
