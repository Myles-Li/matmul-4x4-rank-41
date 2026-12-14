import ExtraUniformImage

/-! # A common row projection of rank four -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter

open Poles
variable {r : Radial 40} {s : Split r} {b : V} {B : r.pairSpace} {J : Finset (Fin 40)}


namespace Arc
variable (f : Arc s)

theorem together (fp : Outside (flatWall r.F) r.y) (fq : Outside (fillWall r.F) r.y)
    {t : ℂ} (h : SpansRows (f.response t)) :
    ∃ η, 4 ≤ rk (projectRow (s.H (f.a+t • f.b) (f.u t)) η) := by
  by_contra! low
  obtain ⟨c,hc⟩ := normalized_dot f.line.nz
  rw [dotProduct_comm] at hc
  let H := s.H (f.a+t • f.b) (f.u t)
  let P := projectRow H
  have d (x) : rk (P x) ≤ 3 := Nat.le_of_lt_succ (low x)
  have common : LinearMap.range (P f.b) ≤ LinearMap.range (P c) := by
    apply uniform_image (d _) (d _) (by rw [← map_add]; exact d _)
    intro x m n
    apply f.stable fp fq t
    rw [map_zero]
    have a := f.killed t x
    rw [add_vecMul,smul_vecMul,show vecMul f.b (H x) = 0 from m,smul_zero,add_zero] at a
    exact f.zero_position hc (s.H_row f.trial.g.cov f.trial.ready (f.finite t) x).1 a m n
  obtain ⟨v,nv,e⟩ := common_kill (d c)
  apply nv
  apply h
  intro i
  let z : perp r.y := ⟨f.z,f.line.yz⟩
  let w : perp r.y := ⟨f.response t i *ᵥ v,hitsY
    (s.H_row f.trial.g.cov f.trial.ready (f.finite t) (slot i)).1 v⟩
  have b : f.b ⬝ᵥ w.val = 0 := by
    unfold w
    dsimp only
    rw [dotProduct_mulVec]
    exact e _ (common ⟨slot i,rfl⟩)
  have a := hitsY (f.killed t (slot i)) v
  change (f.a+t • f.b) ⬝ᵥ w.val = 0 at a
  rw [add_dotProduct,smul_dotProduct,b,smul_zero,add_zero] at a
  have u : z ≠ 0 := fun q => f.line.nz (congrArg Subtype.val q)
  obtain ⟨j,k⟩ := Submodule.mem_span_singleton.mp
    (common_column r.g.toFrame.right_ne f.line.free f.line.tr u f.line.bz f.line.az
      (z := w) b a)
  have o : j • f.z = f.response t i *ᵥ v := congrArg Subtype.val k
  have l : c ⬝ᵥ (f.response t i *ᵥ v) = 0 := by
    rw [dotProduct_mulVec]
    exact e _ ⟨slot i,rfl⟩
  rw [← o,dotProduct_smul,hc,smul_eq_mul,mul_one] at l
  rw [← o,l,zero_smul]

end Arc

end Rank41.Extra

#print axioms Rank41.Extra.Arc.together
