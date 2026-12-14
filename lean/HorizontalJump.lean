import HorizontalLower

/-! # A rank drop selects a projection of rank three -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r} {d : Chart t}
open CoefficientRankSum RectangularCompletion


namespace Chart

def Jump (d : Chart t) := finrank ℂ (t.sliceSpace.map (signal 40 d.j)) = 3

theorem six_slices (d : Chart t) : finrank ℂ t.sliceSpace = 6 := by
  rw [t.dim_slice d.two d.wide,← t.dim_piece,d.live,d.loss]

theorem j_live (d : Chart t) : Audible t d.j := by
  simpa [mix] using d.mix_active (s := e₁) (by simp)

theorem Jump.dim (g : d.Jump) : finrank ℂ (muted t d.j) = 3 := by
  have h := Twv.balance t.sliceSpace (signal 40 d.j)
  rw [show finrank ℂ (t.sliceSpace.map (signal 40 d.j)) = 3 from g,d.six_slices] at h
  exact Nat.add_left_cancel (n := 3) h

theorem jumps (n : ¬d.Intact) : ∃ e : Chart t, e.Jump := by
  let _ := finite_part t.sliceSpace
  rw [Intact] at n
  push Not at n
  obtain ⟨s,k,l⟩ := n
  let u : Two := (s.2,-s.1)
  have nu : u ≠ 0 := by
    intro h
    exact k (Prod.ext (neg_eq_zero.mp (show -s.1 = 0 from congrArg Prod.snd h))
      (congrArg Prod.fst h))
  have j := d.mix_active nu
  obtain ⟨f,m⟩ := d.companion j
  let e : Chart t := ⟨d.toSystem,d.eligible,f,d.mix u,fun _ h a b => m _ h b a⟩
  have q : (LinearMap.ker (d.pencil s)).map (along V s) ≤
      (muted t e.j).map ((signal 40 d.f).prod (signal 40 d.j)) := by
    rintro _ ⟨a,h,rfl⟩
    have g : along V s a ∈ d.signals := by
      rw [← Submodule.ker_mkQ d.signals];exact h
    obtain ⟨w,p,y⟩ := g
    refine ⟨w,⟨p,LinearMap.mem_ker.mpr ?_⟩,y⟩
    change s.2 • signal 40 d.f w + (-s.1) • signal 40 d.j w = 0
    rw [show signal 40 d.f w = s.1 • a from congrArg Prod.fst y,
      show signal 40 d.j w = s.2 • a from congrArg Prod.snd y,neg_smul,
      smul_comm s.2 s.1,add_neg_cancel]
  let _ := finite_part (muted t e.j)
  have z := (Submodule.finrank_mono q).trans (Submodule.finrank_map_le _ _)
  rw [mono_dim _ (along_inj k)] at z
  have a := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr
    (mt LinearMap.range_eq_top.mp l))
  rw [finrank_top,d.relations_dim] at a
  have r := (d.pencil s).finrank_range_add_finrank_ker
  rw [dimV] at r
  have t' := Twv.balance t.sliceSpace (signal 40 e.j)
  rw [d.six_slices] at t'
  refine ⟨e,le_antisymm ?_ (e.large e.eligible e.j_live)⟩
  unfold muted at z
  omega

end Chart

end Rank41.Ten

#print axioms Rank41.Ten.Chart.jumps
#print axioms Rank41.Ten.Chart.Jump.dim
