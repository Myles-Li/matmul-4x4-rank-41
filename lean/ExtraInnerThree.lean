import ExtraInnerCore

/-! # Three constrained rows can be read at one common position -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter

open Poles
variable {r : Radial 40} {s : Split r} {b : V} {B : r.pairSpace} {J : Finset (Fin 40)}


namespace Face
variable (p : Face s) (f : Arc s)

theorem inner_three (fp : Outside (flatWall r.F) r.y) (fq : Outside (fillWall r.F) r.y)
    (el : Eligible (entries r.A) (entries r.N)) :
    ∃ (t : ℂ) (η : V), 3 ≤ rk (p.projectCore (f.a+t • f.b) (f.u t) η) := by
  obtain ⟨j,hj⟩ := normalized_dot p.nv
  obtain ⟨t,h⟩ := p.complete_some f fp fq el hj
  refine ⟨t,?_⟩
  by_contra! low
  obtain ⟨c,hc⟩ := normalized_dot f.line.nz
  rw [dotProduct_comm] at hc
  let b := f.a+t • f.b
  let H := s.H b (f.u t)
  let P := p.projectCore b (f.u t)
  have d (x) : rk (P x) ≤ 2 := Nat.le_of_lt_succ (low x)
  have common : LinearMap.range (P f.b) ≤ LinearMap.range (P c) := by
    apply p.same_core (d _) (by rw [← map_add]; exact d _)
    intro x m n
    apply Subtype.ext
    change x.val = 0
    apply f.stable fp fq t
    rw [map_zero]
    have a := f.killed t x.val
    rw [add_vecMul,smul_vecMul,show vecMul f.b (H x.val) = 0 from m,smul_zero,add_zero] at a
    exact f.zero_position hc (s.H_row f.trial.g.cov f.trial.ready (f.finite t) x.val).1 a m n
  have l : finrank ℂ (LinearMap.range (P c) ⊔ ray j : Submodule ℂ V) ≤ 3 :=
    ((LinearMap.range (P c)).finrank_add_le_finrank_add_finrank (ray j)).trans
      (Nat.add_le_add (d c) (dim_ray j))
  obtain ⟨v,nv,k⟩ := common_kill l
  have e (u) (m : u ∈ LinearMap.range (P c)) := k u (Submodule.mem_sup_left m)
  apply nv
  apply h v (k _ (Submodule.mem_sup_right (in_ray j)))
  intro i
  let x : p.core b := ⟨p.base b i,Submodule.subset_span ⟨i,rfl⟩⟩
  let z : perp r.y := ⟨f.z,f.line.yz⟩
  let w : perp r.y := ⟨p.panelRows f t i *ᵥ v,hitsY
    (s.H_row f.trial.g.cov f.trial.ready (f.finite t) x.val).1 v⟩
  have mb : f.b ⬝ᵥ w.val = 0 := by
    unfold w
    dsimp only
    rw [dotProduct_mulVec]
    exact e _ (common ⟨x,rfl⟩)
  have a := hitsY (f.killed t x.val) v
  change (f.a+t • f.b) ⬝ᵥ w.val = 0 at a
  rw [add_dotProduct,smul_dotProduct,mb,smul_zero,add_zero] at a
  have u : z ≠ 0 := fun q => f.line.nz (congrArg Subtype.val q)
  obtain ⟨j,k⟩ := Submodule.mem_span_singleton.mp
    (common_column r.g.toFrame.right_ne f.line.free f.line.tr u f.line.bz f.line.az
      (z := w) mb a)
  have o : j • f.z = p.panelRows f t i *ᵥ v := congrArg Subtype.val k
  have l : c ⬝ᵥ (p.panelRows f t i *ᵥ v) = 0 := by
    rw [dotProduct_mulVec]
    exact e _ ⟨x,rfl⟩
  rw [← o,dotProduct_smul,hc,smul_eq_mul,mul_one] at l
  change p.panelRows f t i *ᵥ v = 0
  rw [← o,l,zero_smul]

end Face

end Rank41.Extra

#print axioms Rank41.Extra.Face.inner_three
