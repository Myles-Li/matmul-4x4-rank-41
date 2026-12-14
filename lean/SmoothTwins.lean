import SmoothColumns
import TwinChart

/-! # Charts with maximal ranks on all supports -/

noncomputable section
namespace Rank41.Radial
open Module Matrix Rank41.Incidence
variable {n : ℕ} (r : Radial n)

open CoefficientRankSum RectangularCompletion Pencil

theorem twins_on {κ : Type} [Finite κ]
    (P : Square ℂ (Fin n) → V → Prop) (pP : ∀ F, Selectable (P F))
    (K : Square ℂ (Fin n) → κ → Submodule ℂ V) (F : Square ℂ (Fin n)) (hf : Correct F) (size : n ≤ 40) :
    ∃ r s : Radial n, r.Twin s ∧ Outside (K r.F) r.y ∧ Outside (K s.F) s.y ∧
      cols (entries r.A) ⊔ cols (entries r.N) = ⊤ ∧ Eligible (entries r.A) (entries r.N) ∧
      Smooth r.F r.y ∧ Smooth s.F s.y ∧ P r.F r.y ∧ P s.F s.y := by
  obtain ⟨G,i,j,h,e,full⟩ := Wide.oriented F hf (by simpa)
  obtain ⟨A,N,p,hn,same⟩ := nice_pair (U := G.left i) (W := G.left j) e
  obtain ⟨_,_,chart⟩ := nice_chart p
  obtain ⟨_,_,m⟩ := maximize_chart G chart
  let D := reflect G
  let H := fun a => bothInto (first G i) (first G j) (blindAll D a)
  obtain ⟨x,y,g,ld,kg,⟨smx,xx⟩,⟨smy,yy⟩⟩ := m.select_chart
    (Sum.elim (Sum.elim (rowTests D) (rowDetect D)) (K D))
    (Sum.elim (Sum.elim (rowTests G) H) (K G)) 
    ((choose_ranks (maskRows D)).and (pP D)) ((choose_ranks (maskRows G)).and (pP G))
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
    rfl,rfl,rfl,rfl,rfl⟩,tau,sees_of_outside h' o⟩,fun z => kg (.inr z),fun z => ld (.inr z),full,e,smy,smx,yy,xx⟩


theorem smooth_twins {κ : Type} [Finite κ]
    (K : Square ℂ (Fin n) → κ → Submodule ℂ V) (F : Square ℂ (Fin n)) (hf : Correct F) (size : n ≤ 40) :
    ∃ r s : Radial n, r.Twin s ∧ Outside (K r.F) r.y ∧ Outside (K s.F) s.y ∧
      cols (entries r.A) ⊔ cols (entries r.N) = ⊤ ∧ Eligible (entries r.A) (entries r.N) ∧
      Smooth r.F r.y ∧ Smooth s.F s.y := by
  have sel : Selectable (fun _ => True) :=
    ⟨fun _ h _ => h.imp fun _ t => ⟨t,trivial⟩,fun _ _ _ _ => Filter.Eventually.of_forall fun _ => trivial⟩
  obtain ⟨r,s,p,l,d,f,e,u,v,_⟩ := twins_on (fun _ _ => True) (fun _ => sel) K F hf size
  exact ⟨r,s,p,l,d,f,e,u,v⟩

end Rank41.Radial

#print axioms Rank41.Radial.smooth_twins
