import ExtraFive

/-! # A comparison point for any prescribed set of first readings -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter

open Poles
variable {r : Radial 40} {s : Split r} {b : V} {B : r.pairSpace} {J : Finset (Fin 40)}


def incident (r : Radial 40) (J : Finset (Fin 40)) (b : V) :=
  (LinearMap.pi fun i : ↥J => r.F.left i).comp (r.panel b)

theorem incident_at (x : T) (i : ↥J) :
    incident r J b x i = r.F.left i (r.panel b x) := rfl

theorem dominates (r : Radial 40) (J : Finset (Fin 40)) (a : V) :
    General (fun b => rk (incident r J a) ≤ rk (incident r J b)) := by
  refine ⟨⟨a,le_rfl⟩,?_⟩
  intro b hb c
  filter_upwards [keep_rank (incident r J b) (incident r J c)] with t h
  apply hb.trans (h.trans (Submodule.finrank_mono ?_))
  rintro _ ⟨x,rfl⟩
  refine ⟨(x.1,(1-t)*x.2.1,(1-t)*x.2.2),?_⟩
  funext i
  rw [LinearMap.sub_apply,LinearMap.smul_apply,Pi.sub_apply,Pi.smul_apply,
    incident_at,incident_at,incident_at,panel_apply,panel_apply,panel_apply]
  simp only [surface_sub,map_sub,map_add,map_smul,smul_eq_mul]
  ring

structure Trial (r : Radial 40) (s : Split r) : Prop where
  g : r.Strong
  no : ¬r.HasPair
  ready : s.Ready
  more : finrank ℂ r.E < finrank ℂ r.pairSpace
  fa : ∃ b, FreeAt r b
  two : r.I.card = 2
  init : initial r.F r.y
  circuit : s.Circuit

theorem Trial.choose (a : Trial r s) (J : Finset (Fin 40)) (w : V) :
    ∃ b z B, Point r s b ∧ B ∈ r.onPlane b ∧ B ≠ 0 ∧ Sharp r.F z ∧
      z ∈ domain r.y b ∧ rk (incident r J w) ≤ rk (incident r J b) := by
  obtain ⟨P,p,k⟩ := marks (r := r) a.init (fun _ : Empty => ⊥) (fun i => i.elim)
  obtain ⟨b,⟨hb,high⟩,pt⟩ := Split.point_in a.g.cov a.no a.ready a.more a.fa
    (joint_general p (dominates r J w))
  obtain ⟨Q,⟨⟨v,hv⟩,_⟩,q⟩ := k _ hb
  obtain ⟨z,f,_,yz,bz,_⟩ := q v hv
  obtain ⟨B,m,nb⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := r.slice b) a.more)
  exact ⟨b,z,B,pt,m,nb,f,⟨yz,bz⟩,high⟩

end Rank41.Extra

#print axioms Rank41.Extra.Trial.choose
