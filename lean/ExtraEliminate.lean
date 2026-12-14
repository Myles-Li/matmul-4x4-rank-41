import ExtraCenterBill

/-! # No exceptional word in dimension thirteen -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter

open Poles
variable {r : Radial 40} {s : Split r} {b : V} {B : r.pairSpace} {J : Finset (Fin 40)}


theorem Trial.impossible (t : Trial r s) (o : Outside (Minor.walls r.F) r.y)
    (gg : Outside (fun J => ann (ground r.F J)) r.y)
    (w : Outside (Poles.walls r.F) r.y)
    (fp : Outside (flatWall r.F) r.y) (fq : Outside (fillWall r.F) r.y)
    (f : r.BroadColumns) (g : simultaneous r.F r.y) (k : Turn.Choice r.F r.y)
    (e : Eligible (entries r.A) (entries r.N)) (h : 2 ≤ finrank ℂ r.H) : False := by
  have five := t.five_only o gg w fp fq f g k e h
  obtain ⟨x,_⟩ := t.arc o gg w general_all
  have dim := (s.remaining_dim x.inf x.base x.nv t.circuit t.two five).1
  obtain ⟨p⟩ := Split.face t dim
  obtain ⟨W,a,l⟩ := t.regular f g
  obtain ⟨A,u,v⟩ := x.broad_open fp fq
  obtain ⟨z,η,hz⟩ := p.inner_three x fp fq e
  have th := p.open_three t ⟨_,x.unique z,x.u z,x.finite z,x.nz z,η,hz⟩
  have gen := joint_general (joint_general a (Turn.guide_open k (Turn.key s)))
    (joint_general u th)
  by_cases d : finrank ℂ r.E ≤ 3
  · obtain ⟨c,m⟩ := x.ends_open d h
    obtain ⟨y,⟨⟨⟨i,j⟩,v0,_⟩,q⟩,z,rp,opt⟩ :=
      t.refined_arc o gg w (joint_general gen m) p.Optimal
        (fun _ r _ => p.optimal_open r.1.2.2)
    exact p.exclude y fp fq e five dim (l _ i) j opt z (v _ v0) (fun _ => y.radial_best rp q)
  obtain ⟨y,⟨⟨i,j⟩,v0,_⟩,z,_,opt⟩ :=
    t.refined_arc o gg w gen p.Optimal (fun _ r _ => p.optimal_open r.2.2)
  apply p.exclude y fp fq e five dim (l _ i) j opt z (v _ v0)
  intro d3
  have c := scores_bound y.curve
  rw [y.span,finrank_top,d3] at c
  have l := t.more
  omega

end Rank41.Extra

#print axioms Rank41.Extra.Trial.impossible
