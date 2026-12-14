import NineSpan

/-! # A plane of common columns has at most two independent words -/

noncomputable section
namespace Rank41.Nine
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv
open CoefficientRankSum RectangularCompletion

variable {r s : Radial 40} {t : Twv.Frame r}


variable (m : r.Mirror s) (t : Twv.Frame r)

theorem killed {u : r.pairSpace} (h : u ∈ r.onPlane s.p) : t.A s.p u = 0 := by
  apply t.ok.1
  rw [t.read,map_zero]
  exact h

def project (s : Radial 40) (a : V) : r.onPlane s.p →ₗ[ℂ] window t s :=
  ((t.A a).domRestrict (r.onPlane s.p)).codRestrict (window t s) (fun u => by
    change t.res (t.A s.p (t.A a u.val)) = 0
    rw [t.res_switch,killed t u.property,map_zero,map_zero])

include m in
theorem separated (no : ¬r.HasPair) {u : r.onPlane s.p} (n : u ≠ 0)
    {a b : ℂ} (e : a • project t s s.d u + b • project t s s.e u = 0) :
    a = 0 ∧ b = 0 := by
  have h : a • t.A s.d u.val + b • t.A s.e u.val = 0 := congrArg Subtype.val e
  let F := (t.A.flip u.val)
  have j : 2 ≤ rk F := by
    apply (grid_rank no (u := u.val) (fun z => n (Subtype.ext z))).trans
    apply rk_mono
    intro c q
    change r.slice c u.val = 0
    rw [← t.read,show t.A c u.val = 0 from q,map_zero]
  have p : normalSpace s.x s.p ≤ LinearMap.ker F := by
    apply sup_le
    · apply (Submodule.span_singleton_le_iff_mem _ _).mpr
      rw [m.sx]; exact t.read_y _
    apply (Submodule.span_singleton_le_iff_mem _ _).mpr
    exact killed t u.property
  have v : FreeRow s.x s.p := free_row_iff.mpr fun z => by
    obtain ⟨l,k⟩ := Submodule.mem_span_singleton.mp z
    exact s.pure.independent l k.symm
  have r := F.finrank_range_add_finrank_ker
  rw [dimV] at r
  unfold rk at j
  have y := Submodule.eq_of_le_of_finrank_le p (by
    rw [dim_normalSpace s.g.toFrame.left_ne v];omega)
  have x : a • s.d + b • s.e ∈ normalSpace s.x s.p := y.ge
    (LinearMap.mem_ker.mpr (by rw [map_add,map_smul,map_smul];exact h))
  obtain ⟨c,l,d,k,g⟩ := Submodule.mem_sup.mp x
  obtain ⟨i,rfl⟩ := Submodule.mem_span_singleton.mp l
  obtain ⟨j,rfl⟩ := Submodule.mem_span_singleton.mp k
  have q := congrArg s.obs g
  have w := congrArg s.obsN g
  simp only [map_add,map_smul,s.obs_x,s.obs_p,s.obsN_x,s.obsN_p,
    show s.obs s.d = 1 from s.g.ad,show s.obs s.e = 0 from s.g.ae,
    show s.obsN s.d = 0 from s.g.nd,show s.obsN s.e = 1 from s.g.ne,
    mul_zero,smul_eq_mul,mul_one,zero_add,add_zero] at q w
  exact ⟨q.symm,w.symm⟩

include m in
theorem common_le (no : ¬r.HasPair) (d : finrank ℂ (window t s) = 3) :
    finrank ℂ (r.onPlane s.p) ≤ 2 := by
  by_contra! l
  have pos : 0 < finrank ℂ (r.onPlane s.p) := by omega
  have bound : finrank ℂ (window t s) ≤ finrank ℂ (r.onPlane s.p) := by omega
  rcases singular_member (A := ↥(r.onPlane s.p)) (B := ↥(window t s)) (project t s s.d) (project t s s.e)
    pos bound with ⟨x,n,h⟩|⟨c,x,n,h⟩
  · exact one_ne_zero (separated m t no n (a := 1) (b := 0) (by simp [h])).1
  exact one_ne_zero (separated m t no n (a := -c) (b := 1) (by rw [h,one_smul,← add_smul,neg_add_cancel,zero_smul])).2

end Rank41.Nine

#print axioms Rank41.Nine.separated
#print axioms Rank41.Nine.common_le
