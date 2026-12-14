import ExtraTwoSaved

/-! # The exceptional block has exactly five labels -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter

open Poles
variable {r : Radial 40} {s : Split r} {b : V} {B : r.pairSpace} {J : Finset (Fin 40)}


theorem Trial.five_only (t : Trial r s) (o : Outside (Minor.walls r.F) r.y)
    (gg : Outside (fun J => ann (ground r.F J)) r.y)
    (w : Outside (Poles.walls r.F) r.y)
    (fp : Outside (flatWall r.F) r.y) (fq : Outside (fillWall r.F) r.y)
    (f : r.BroadColumns) (p : simultaneous r.F r.y) (k : Turn.Choice r.F r.y)
    (e : Eligible (entries r.A) (entries r.N)) (h : 2 ≤ finrank ℂ r.H) :
    s.block.card = 5 := by
  obtain ⟨W,g,a⟩ := t.regular f p
  have u := joint_general g (Turn.guide_open k (Turn.key s))
  by_cases d : finrank ℂ r.E ≤ 3
  · obtain ⟨x,_⟩ := t.arc o gg w general_all
    obtain ⟨A,l,b⟩ := x.broad_open fp fq
    obtain ⟨η,m⟩ := x.ends_open d h
    obtain ⟨y,⟨⟨i,j⟩,v,q⟩,z,rp⟩ :=
      t.strong_arc o gg w (joint_general u (joint_general l m))
    exact y.force_five fp fq z (a _ i) j e rp q (b _ v)
  obtain ⟨x,⟨i,j⟩,z,_⟩ := t.strong_arc o gg w u
  rcases x.size_floor fp fq z (a _ i) j e with y|⟨_,d3,_⟩
  · exact y
  have y := scores_bound x.curve
  rw [x.span,finrank_top,d3] at y
  have l := t.more
  omega

end Rank41.Extra

#print axioms Rank41.Extra.Trial.five_only
