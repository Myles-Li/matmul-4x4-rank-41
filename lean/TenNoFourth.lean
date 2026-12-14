import TenChain

/-! # Absence of a fourth symmetric tensor on the chosen hyperplane -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r}


namespace System
variable (g : System t) {c d : V}

include g

theorem shear (ne : ¬ Eigenline (t.A c) (t.A d))
    {u : r.pairSpace} (nu : u ≠ 0) (h : ∀ a b e, t.comm a b (t.A e u) = 0)
    (q : t.A c u ∉ Submodule.span ℂ {u}) : False := by
  have : Nontrivial r.pairSpace := finrank_pos_iff.mp (g.dim.symm ▸ (by decide : 0 < 4))
  have m := comm_rank ne
  change 2 ≤ rk (t.comm c d) at m
  have k := (t.comm c d).finrank_range_add_finrank_ker
  rw [g.dim] at k
  unfold rk at m
  have small : finrank ℂ (LinearMap.ker (t.comm c d)) ≤ 2 := by omega
  have j (a b : V) : t.comm a b u = 0 := by simpa only [t.normalized] using h a b t.b
  obtain ⟨a,b,l⟩ := pair_expansion small (j c d) nu (h c d c) q (t.A d u) (h c d d)
  let f := d - a • t.b - b • c
  have action (x : r.pairSpace) : t.A f x = t.A d x - a • x - b • t.A c x := by
    simp only [f,map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,t.normalized]
  have free : ¬ Eigenline (t.A c) (t.A f) := by
    rintro ⟨x,nx,i,j,ic,jf⟩
    rw [action,ic,sub_eq_iff_eq_add,sub_eq_iff_eq_add] at jf
    exact ne ⟨x,nx,i,j + b*i + a,ic,by rw [jf,add_smul,add_smul,mul_smul]⟩
  have f0 : t.A f u = 0 := by rw [action,l,add_sub_cancel_left,sub_self]
  have f1 := sub_eq_zero.mp ((t.comm_apply f c u).symm.trans (j f c))
  have f2 := sub_eq_zero.mp ((t.comm_apply f c (t.A c u)).symm.trans (h f c c))
  rw [f0,map_zero] at f1
  rw [f1,map_zero] at f2
  exact g.chain free nu f0 f1 f2

theorem no_fourth (u : r.pairSpace) (h : ∀ a b e, t.comm a b (t.A e u) = 0) :
    u = 0 := by
  by_contra nu
  obtain ⟨c,d,ne⟩ := t.two_tests g.no (by rw [g.dim];decide)
  by_cases q : t.A c u ∈ Submodule.span ℂ {u}
  · by_cases p : t.A d u ∈ Submodule.span ℂ {u}
    · obtain ⟨a,l⟩ := Submodule.mem_span_singleton.mp q
      obtain ⟨b,k⟩ := Submodule.mem_span_singleton.mp p
      exact ne ⟨u,nu,a,b,l.symm,k.symm⟩
    exact g.shear (c := d) (d := c) (by
      rintro ⟨x,nx,a,b,i,j⟩
      exact ne ⟨x,nx,b,a,j,i⟩) nu h p
  exact g.shear ne nu h q

end System

end Rank41.Ten

#print axioms Rank41.Ten.System.no_fourth
