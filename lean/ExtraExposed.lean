import ExtraImpossible

/-! # A lost physical direction gives four invisible inputs -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter

open Poles
variable {r : Radial 40} {s : Split r} {b : V} {B : r.pairSpace} {J : Finset (Fin 40)}


variable {z : V}

theorem common_four (a : Trial r s) (m : B ∈ r.onPlane b) (l : s.coefficient b B ≠ 0) :
    ∃ D : Submodule ℂ T, 4 ≤ finrank ℂ D ∧ ∀ x ∈ D, s.coefficient b B x = 0 ∧
      ∀ i ∈ s.block, r.F.left i (r.panel b x) = 0 := by
  let U := LinearMap.ker (s.coefficient b B)
  have low : 5 ≤ finrank ℂ U := by
    have k := (s.coefficient b B).finrank_range_add_finrank_ker
    have u := (LinearMap.range (s.coefficient b B)).finrank_le
    rw [dimT] at k
    rw [finrank_self] at u
    unfold U
    omega
  obtain ⟨M,e⟩ := (s.tied a.g.cov a.ready m).outer l
  have sub : U.map (s.traceOn b) ≤ line s.k := by
    rintro _ ⟨x,h,rfl⟩
    rw [s.trace_eq,a.circuit.kernel,e,show s.coefficient b B x = 0 from h,zero_smul]
  have y := (Submodule.finrank_mono sub).trans (line_le s.k)
  have p := Twv.balance U (s.traceOn b)
  refine ⟨U ⊓ LinearMap.ker (s.traceOn b),?_,fun x hx => ⟨hx.1,fun i hi => s.vanish a.g.cov hx.2 _ (Finset.mem_union_right _ hi)⟩⟩
  exact (show ∀ x y z : ℕ, 5 ≤ z → x ≤ 1 → x+y=z → 4 ≤ y by intros; omega) _ _ _ low y p

theorem Trial.exposed (a : Trial r s) (m : B ∈ r.onPlane b)
    (inj : Function.Injective (r.shot b B)) {t : T} (nt : t ≠ 0)
    (e : s.H b B t = 0) :
    4 ≤ finrank ℂ (freeInputs r.F (lit r.F (r.panel b t)) ⊓ RowsOff r.y :
      Submodule ℂ Mat4) := by
  have h := s.H_eq a.g.cov m t
  rw [e,map_zero,zero_add] at h
  have ne : s.coefficient b B ≠ 0 := by
    intro l
    rw [l,LinearMap.zero_apply,zero_smul] at h
    exact nt (inj (h.symm.trans (map_zero _).symm))
  obtain ⟨D,d,ok⟩ := common_four a m ne
  have embed : Function.Injective ((s.H b B).domRestrict D) := by
    intro x y v
    apply Subtype.ext
    apply inj
    rw [← s.H_eq a.g.cov m,← s.H_eq a.g.cov m,(ok _ x.property).1,(ok _ y.property).1,
      show s.H b B x.val = s.H b B y.val from v]
  have sub : LinearMap.range ((s.H b B).domRestrict D) ≤
      freeInputs r.F (lit r.F (r.panel b t)) ⊓ RowsOff r.y := by
    rintro _ ⟨x,rfl⟩
    refine ⟨?_,(s.H_row a.g.cov a.ready m _).1⟩
    intro i hi
    have ip := (lit_iff i).mp hi
    have live : i ∉ r.I := fun j => ip (r.panel_off a.g.cov _ _ _ (r.silent _ j))
    have y := congrFun (s.H_eq a.g.cov m x.val) i
    rw [(ok _ x.property).1,zero_smul,add_zero,send_apply,shot_apply,send_apply] at y
    apply (mul_eq_zero.mp (show r.F.left i r.X * r.F.right i (s.H b B x.val) = 0 from ?_)).resolve_left (r.active_nonzero i live)
    rw [y]
    by_cases u : i ∈ s.block
    · rw [(ok _ x.property).2 _ u,zero_mul]
    have w := congrFun h i
    rw [Pi.smul_apply,not_ne_iff.mp (mt (s.in_block i).mpr u),smul_zero,shot_apply,send_apply] at w
    rw [(mul_eq_zero.mp w.symm).resolve_left ip,mul_zero]
  exact d.trans ((LinearMap.finrank_range_of_inj embed).ge.trans (Submodule.finrank_mono sub))

end Rank41.Extra

#print axioms Rank41.Extra.Trial.exposed
