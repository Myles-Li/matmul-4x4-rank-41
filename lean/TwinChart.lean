import BlindAll
import DoubleBound

/-! # Reflected radial data at one chart -/

noncomputable section
namespace Rank41.Radial
open Module Matrix Rank41.Incidence
variable {n : ℕ} (r : Radial n)


open CoefficientRankSum RectangularCompletion Pencil

def axis (t : ℂ) : V := entries r.A *ᵥ r.y + t • (entries r.N *ᵥ r.y)

structure Mirror (s : Radial n) : Prop where
  front : r.Strong
  back : s.Strong
  flip : s.F = reflect r.F
  fi : s.i = r.i
  fj : s.j = r.j
  sx : s.x = r.y
  sy : s.y = r.x

structure Twin (s : Radial n) : Prop extends r.Mirror s where
  sees : ∃ t, Sees s.F (r.axis t)

theorem twins_extra {κ : Type} [Finite κ]
    (K : Square ℂ (Fin n) → κ → Submodule ℂ V) (F : Square ℂ (Fin n)) (hf : Correct F) (size : n ≤ 40) :
    ∃ r s : Radial n, r.Twin s ∧ Outside (K r.F) r.y ∧ Outside (K s.F) s.y ∧
      cols (entries r.A) ⊔ cols (entries r.N) = ⊤ ∧ Eligible (entries r.A) (entries r.N) := by
  obtain ⟨G,i,j,h,e,full⟩ := Wide.oriented F hf (by simpa)
  obtain ⟨A,N,p,hn,same⟩ := nice_pair (U := G.left i) (W := G.left j) e
  obtain ⟨_,_,chart⟩ := nice_chart p
  obtain ⟨_,_,m⟩ := maximize_chart G chart
  let D := reflect G
  let H := fun a => bothInto (first G i) (first G j) (blindAll D a)
  obtain ⟨x,y,g,ld,kg⟩ := m.two_sided
    (Sum.elim (Sum.elim (rowTests D) (rowDetect D)) (K D))
    (Sum.elim (Sum.elim (rowTests G) H) (K G))
  have l : Outside (Sum.elim (rowTests D) (rowDetect D)) x := fun z => ld (.inl z)
  have k : Outside (Sum.elim (rowTests G) H) y := fun z => kg (.inl z)
  have hg := g.toChart.transfer same
  have hd : Chart (D.left i) (D.left j) y x := hg.flip
  have cp (M) (a : G.left i M = 0) (b : G.left j M = 0) : Respects G (vecMulVec x y) M := by
    obtain ⟨a',b'⟩ := (same M).mpr ⟨a,b⟩
    exact g.covers p.high hn M a' b'
  have cq (M) (a : D.left i M = 0) (b : D.left j M = 0) : Respects D (vecMulVec y x) M := by
    intro v hv
    apply cp (trMat M) a b v
    change G.left v (trMat (vecMulVec y x)) = 0 at hv
    rwa [tr_outer] at hv
  obtain ⟨d,f,c,fr⟩ := hg.frame
  obtain ⟨d',f',c',fr'⟩ := hd.frame
  have u : GeneralPoint G i j x y d f c := ⟨fr,g.detects,fun _ _ => cp _⟩
  have u' : GeneralPoint D i j y x d' f' c' :=
    ⟨fr',detects_of_outside (fun a => l (.inr a)),fun _ _ => cq _⟩
  have h' := reflect_correct G h
  obtain ⟨a,b,c₁⟩ := Pure.choose fr
  obtain ⟨a',b',c₂⟩ := Pure.choose fr'
  obtain ⟨v,t⟩ := normalized_dot fr.right_ne
  obtain ⟨v',t'⟩ := normalized_dot fr'.right_ne
  have yo : Outside H y := fun z => k (.inr z)
  obtain ⟨tau,o⟩ := (good_line (H := blindAll D) full yo).exists
  exact ⟨⟨G,h,i,j,x,y,d,f,c,u,a,b,c₁,v,t,active_output h u hg.row⟩,
    ⟨D,h',i,j,y,x,d',f',c',u',a',b',c₂,v',t',active_output h' u' hd.row⟩,
    ⟨⟨⟨hg.row,cp,fun z => k (.inl z)⟩,⟨hd.row,cq,fun z => l (.inl z)⟩,
    rfl,rfl,rfl,rfl,rfl⟩,tau,sees_of_outside h' o⟩,fun z => kg (.inr z),fun z => ld (.inr z),full,e⟩

theorem twins (F : Square ℂ (Fin n)) (hf : Correct F) (size : n ≤ 40) :
    ∃ r s : Radial n, r.Twin s := by
  obtain ⟨r,s,m,_⟩ := twins_extra (fun _ (_ : Unit) => ⊤) F hf size
  exact ⟨r,s,m⟩

variable {r} {s : Radial n}

theorem Mirror.left (m : r.Mirror s) (k : Fin n) (L : Mat4) :
    s.F.left k L = r.F.left k (trMat L) := by rw [m.flip]; rfl

theorem Mirror.right (m : r.Mirror s) (k : Fin n) (B : Mat4) :
    s.F.right k B = pairing (r.F.output k) B := by rw [m.flip]; rfl

theorem Mirror.scores (m : r.Mirror s) : r.score s.p = 0 ∧ r.scoreN s.p = 0 := by
  have a := s.pure.ap
  have b := s.pure.np
  rw [m.left,m.sy,m.fi,tr_outer] at a
  rw [m.left,m.sy,m.fj,tr_outer] at b
  exact ⟨a,b⟩

theorem Mirror.indep (m : r.Mirror s) (a : ℂ) : s.p ≠ a • r.y := by
  rw [← m.sx]
  exact s.pure.independent a

theorem reflect_twice (F : Square ℂ (Fin n)) : reflect (reflect F) = F := by
  cases F with
  | mk l q C =>
    change Formula.mk l (fun i => pairing (entries (q i)))
      (fun i => entries (pairing (C i))) = _
    simp only [pairing_entries,entries_pairing]

theorem Mirror.reverse (m : r.Mirror s) : s.Mirror r :=
  ⟨m.back,m.front,by rw [m.flip,reflect_twice],m.fi.symm,m.fj.symm,m.sy.symm,m.sx.symm⟩

end Rank41.Radial

#print axioms Rank41.Radial.twins
#print axioms Rank41.Radial.Mirror.scores
