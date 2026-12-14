import ExtraForced

/-! # A fifteen-dimensional output after removing the five labels -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter

open Poles
variable {r : Radial 40} {s : Split r} {b : V} {B : r.pairSpace} {J : Finset (Fin 40)}


namespace Split
variable (s : Split r)

def remaining := LinearMap.range ((out r.F).domRestrict (supportedOff s.rest))

theorem remaining_dim (p : Point r s b) (m : B ∈ r.onPlane b) (nb : B ≠ 0)
    (c : s.Circuit) (two : r.I.card = 2) (five : s.block.card = 5) :
    finrank ℂ s.remaining = 15 ∧ finrank ℂ (outKer r.F s.rest) = 18 := by
  have a := p.block_budget m nb c
  have d := s.clear p.ready c p.g
  have y := (s.traceOn b).finrank_range_add_finrank_ker
  rw [dimT] at y
  have e := s.trace_bound (b := b) c
  have u := (p.ready b).dim
  unfold rk at e u
  have w := blends_size (LinearMap.ker (s.traceOn b))
  have f : 4 ≤ finrank ℂ (LinearMap.ker (s.traceOn b)) := by omega
  have l : finrank ℂ (LinearMap.ker (s.traceOn b)) ≤ 6 := by omega
  have t := off_bound r.F s.rest
  rw [Fintype.card_fin,show s.rest.card = 7 by
    rw [rest,Finset.card_union_of_disjoint s.active_block,two,five]] at t
  unfold remaining rest at *
  interval_cases q : finrank ℂ (LinearMap.ker (s.traceOn b)) <;> omega

theorem remaining_send {M : Mat4} (h : M ∈ untouched r s.rest) (N : Mat4) :
    M * N ∈ s.remaining := by
  have e : send r.F M N ∈ supportedOff s.rest := by
    apply (Rank41.off_iff _ _).mpr
    intro i hi
    rw [send_apply,show r.F.left i M = 0 from congrFun (LinearMap.mem_ker.mp h) ⟨i,hi⟩,zero_mul]
  exact ⟨⟨_,e⟩,recover r.F r.correct M N⟩

theorem dark (g : r.Covered) {M : Mat4} (h : s.signals M = 0) :
    r.adjust M ∈ untouched r s.rest := by
  apply LinearMap.mem_ker.mpr
  funext i
  change r.F.left i (r.adjust M) = 0
  rcases Finset.mem_union.mp i.property with w|w
  · exact g _ (r.adjust_A M) (r.adjust_N M) _ (r.silent _ w)
  have z : r.scale (r.adjust M) s.k i = 0 := congrFun h i.val
  rw [scale_apply] at z
  exact (div_eq_zero_iff.mp ((mul_eq_zero.mp z).resolve_right ((s.in_block _).mp w))).resolve_right
    (r.active_nonzero _ (Finset.disjoint_right.mp s.active_block w))

theorem large_dark (t : Trial r s) : 10 ≤ finrank ℂ (untouched r s.rest) := by
  let L := s.signals.prod (r.A.prod r.N)
  have k : LinearMap.ker L ≤ untouched r s.rest := by
    intro M m
    have h := s.dark t.g.cov (M := M) (congrArg Prod.fst (LinearMap.mem_ker.mp m))
    have e : r.A M = 0 := congrArg (fun p => p.2.1) (LinearMap.mem_ker.mp m)
    have f : r.N M = 0 := congrArg (fun p => p.2.2) (LinearMap.mem_ker.mp m)
    rwa [adjust_eq,e,f,zero_smul,zero_smul,sub_zero,sub_zero] at h
  apply le_trans _ (Submodule.finrank_mono k)
  have q : rk (r.A.prod r.N) ≤ 2 := (LinearMap.range _).finrank_le.trans
    (by rw [finrank_prod,finrank_self])
  have j : rk L ≤ 6 := (rk_prod _ _).trans (Nat.add_le_add (s.four t.ready t.circuit) q)
  have m := L.finrank_range_add_finrank_ker
  rw [dimM] at m
  unfold rk at j
  omega

end Split

end Rank41.Extra

#print axioms Rank41.Extra.Split.remaining_dim
#print axioms Rank41.Extra.Split.large_dark
