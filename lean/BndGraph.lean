import BndNoNode
import CarryMotion

/-! # The obstruction on first matrices killing a test column -/

noncomputable section
namespace Rank41.Radial.Bnd
open Module Matrix Rank41.Incidence Restriction Pencil

variable {r s : Radial 40} {z : perp s.y} {u v : V}

/-- A physical test pair whose mate has the same column. -/
structure Column (m : r.Mirror s) (z : perp s.y) (u v : V) : Prop where
  nz : z.val ≠ 0
  nu : u ≠ 0
  step : r.Transfers (vecMulVec z.val u) r.P (vecMulVec z.val v)

theorem column_of_test (m : r.Mirror s) (full : r.H = ⊤) (nz : z.val ≠ 0)
    (nu : u ≠ 0) (a : vecMulVec z.val u ∈ r.firstPanel) :
    ∃ v, Column m z u v := by
  let C := vecMulVec z.val u
  let D := r.nextTest C
  obtain ⟨t,ht⟩ := normalized_dot nz
  let v := vecMul t D
  have eq : vecMulVec z.val v = D := by
    apply Matrix.mulVec_injective
    funext h
    obtain ⟨b,hb⟩ := (r.H_mem h).mp (by rw [full]; trivial)
    have d : D *ᵥ h = (u ⬝ᵥ b) • z.val :=
      (r.test_eval m.front.cov a hb).trans (outer_apply _ _ _)
    unfold v
    rw [outer_apply,← dotProduct_mulVec,d,dotProduct_smul,dotProduct_comm t z.val,
      ht,smul_eq_mul,mul_one]
  refine ⟨v,nz,nu,?_⟩
  rw [eq]
  intro w hw
  exact r.step_test a ((Rank41.off_iff _ _).mpr hw)

namespace Column
variable {m : r.Mirror s} (a : Column m z u v)

def rawClass (r : Radial 40) (z : perp s.y) (u : V) :
    s.allowed z →ₗ[ℂ] r.S →ₗ[ℂ] ℂ where
  toFun M := (pairing (vecMulVec z.val u)).comp ((r.decode (trMat M.val)).domRestrict r.S)
  map_add' A B := by
    apply LinearMap.ext
    intro w
    have e : r.scale (trMat (A.val + B.val)) w.val =
        r.scale (trMat A.val) w.val + r.scale (trMat B.val) w.val := by
      funext i
      simp only [map_add,scale_apply,Pi.add_apply,add_div,add_mul]
    change pairing _ (out r.F (r.scale (trMat (A.val + B.val)) w.val)) = _
    rw [e,map_add,map_add]
    rfl
  map_smul' t A := by
    apply LinearMap.ext
    intro w
    have e : r.scale (trMat (t • A.val)) w.val =
        t • r.scale (trMat A.val) w.val := by
      funext i
      simp only [map_smul,scale_apply,Pi.smul_apply,smul_eq_mul]
      ring
    change pairing _ (out r.F (r.scale (trMat (t • A.val)) w.val)) = _
    rw [e,map_smul,map_smul]
    rfl

include a in
theorem factors (M : s.allowed z) : r.both ≤ LinearMap.ker (rawClass r z u M) := by
  have ok := m.reverse.keep (loses M)
  apply sup_le
  · rintro _ ⟨B,rfl⟩
    change pairing (vecMulVec z.val u) (r.decode (trMat M.val) (send r.F r.X B.val)) = 0
    rw [r.decode_x _ ok,pairing_shift,show (trMat M.val).transpose = M.val from rfl,
      kill_outer M,map_zero]
  rintro _ ⟨B,rfl⟩
  change pairing (vecMulVec z.val u) (r.decode (trMat M.val) (send r.F r.P B.val)) = 0
  rw [r.decode_exchange,← a.step _ (r.off_send ok _),recover _ r.correct,pairing_shift,
    show (trMat M.val).transpose = M.val from rfl,kill_outer M,map_zero]

def obstruction (a : Column m z u v) : s.allowed z →ₗ[ℂ] r.Q →ₗ[ℂ] ℂ :=
  descend (rawClass r z u) r.both a.factors

abbrev sources (a : Column m z u v) := LinearMap.ker a.obstruction
abbrev first (a : Column m z u v) := (s.allowed z).subtype.comp a.sources.subtype
abbrev second (a : Column m z u v) :=
  s.splitWord.comp ((pack s.F (vecMulVec z.val u)).comp a.first)

theorem large : 10 ≤ finrank ℂ r.Q + finrank ℂ a.sources := by
  have d := a.obstruction.finrank_range_add_finrank_ker
  have u := (LinearMap.range a.obstruction).finrank_le
  rw [finrank_linearMap,finrank_self,mul_one] at u
  exact (s.allowed_large m.back.cov z).trans (d.symm.le.trans (Nat.add_le_add_right u _))

theorem vanishes (M : a.sources) : r.VanishesOn (vecMulVec z.val u) (trMat (a.first M)) := by
  intro w hw
  exact LinearMap.congr_fun (show a.obstruction M.val = 0 from M.property)
    (r.both.mkQ ⟨w,hw⟩)

theorem word (M : a.sources) :
    send s.F s.X (a.second M) = send s.F (a.first M) (vecMulVec z.val u) := by
  obtain ⟨D,hD⟩ := r.transfer_exists (a.vanishes M)
  have eq : send s.F s.X D = send s.F (a.first M) (vecMulVec z.val u) :=
    r.transfer_word m hD (m.reverse.keep (loses M.val))
  change send s.F s.X (s.splitWord (send s.F (a.first M) (vecMulVec z.val u))) = _
  rw [← eq,s.splitWord_eq]

theorem off (M : a.sources) : vecMul s.y (a.second M) = 0 :=
  s.silent_lift (a.word M) (kill_outer M.val u)

theorem first_inj : Function.Injective a.first :=
  fun _ _ e => Subtype.ext (Subtype.ext e)

theorem exchange (M N : a.sources) : a.first M * a.second N = a.first N * a.second M :=
  s.commute_lifts (a.word N) (a.word M) (loses N.val) (loses M.val)


include a

theorem rows (p : r.Selected) (q : s.Selected) (full : r.BroadColumns) :
    2 ≤ finrank ℂ (fiber (freeInputs s.F (s.missing z u)) z.val) := by
  let T := fiber (freeInputs s.F (s.missing z u)) z.val
  have tu : u ∈ T := fun i hi => ((s.missing_iff i).mp hi).1
  have w := r.transfer_word m a.step (r.g.pure_respects r.pure)
  have tv : v ∈ T := s.missing_word _ _ w
  have lt : ray u < T := by
    apply lt_of_le_of_ne ((Submodule.span_singleton_le_iff_mem _ _).mpr tu)
    intro e
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (e.ge tv)
    apply no_node m p q full a.nz a.nu c
    apply (r.node_iff _ _).mpr
    intro i hi hn
    have t := a.step _ (r.off_single hi)
    rw [(r.on_single i).1,(r.on_single i).2,← hc,vecMulVec_smul,pairing_swap,
      map_smul,pairing_swap (r.F.output i),map_smul,smul_eq_mul,smul_eq_mul] at t
    exact mul_right_cancel₀ (by rw [pairing_swap]; exact hn) t.symm
  have k := Submodule.finrank_lt_finrank_of_lt lt
  rw [show finrank ℂ (ray u) = 1 from finrank_span_singleton a.nu] at k
  exact k

set_option maxHeartbeats 800000 in
theorem not_small (p : r.Selected) (q : s.Selected) (full : r.BroadColumns)
    (small : finrank ℂ r.Q ≤ 3) : False := by
  let : AddCommGroup a.sources := Module.addCommMonoidToAddCommGroup ℂ
  have d := a.large
  have f : 7 ≤ finrank ℂ a.sources := by omega
  apply Three.no_thirty
  refine (s.support_kernel q.reg (by decide) (s.missing z u) a.first a.second a.first_inj
    (fun x => loses x.val) (z := z) (fun e => a.nz (congrArg Subtype.val e))
    (fun x => kill_z x.val) a.off a.exchange (a.rows p q full)
    (fun x => s.missing_word _ _ (a.word x)) ?_ f).2.2
  intro x hx i hi
  have w := a.word x
  rw [hx,map_zero] at w
  by_cases e : i ∈ s.I
  · exact loses x.val _ (s.silent i e)
  exact (mul_eq_zero.mp (congrFun w.symm i)).resolve_right
    (fun t => hi ((s.missing_iff i).mpr ⟨t,e⟩))

set_option maxHeartbeats 800000 in
theorem hits_p (see : Sees s.F z.val) (small : finrank ℂ r.Q ≤ 4) :
    ∃ x : a.sources, a.first x = s.P := by
  let : AddCommGroup a.sources := Module.addCommMonoidToAddCommGroup ℂ
  have d := a.large
  have f : 6 ≤ finrank ℂ a.sources := by omega
  have nz : z ≠ 0 := fun e => a.nz (congrArg Subtype.val e)
  have mono (x : a.sources) (e : a.second x = 0) : a.first x = 0 := by
    have w := a.word x
    rw [e,map_zero] at w
    have h : a.first x ∈ unseen s.F (vecMulVec z.val u) := w.symm
    rwa [Submodule.finrank_eq_zero.mp (see _ a.nu),Submodule.mem_bot] at h
  obtain ⟨w,nw,h⟩ := s.second_kernel a.first a.second a.first_inj
    (fun x => loses x.val) nz (fun x => kill_z x.val) a.off a.exchange mono f
  have sub : LinearMap.range a.first ≤ s.flat z w := by
    rintro _ ⟨x,rfl⟩
    exact ⟨x.val.property,h x⟩
  have eq := Submodule.eq_of_le_of_finrank_le sub (by
    rw [LinearMap.finrank_range_of_inj a.first_inj]
    exact (s.flat_dim nz nw).trans f)
  apply eq.ge
  refine ⟨(s.allowed_iff _).mpr ⟨?_,s.g.pure_respects s.pure⟩,?_⟩
  · rw [P,outer_apply,show s.y ⬝ᵥ z.val = 0 from z.property,zero_smul]
  change s.P *ᵥ w.val = 0
  rw [P,outer_apply,show s.y ⬝ᵥ w.val = 0 from w.property,zero_smul]

end Column
end Rank41.Radial.Bnd

#print axioms Rank41.Radial.Bnd.column_of_test
#print axioms Rank41.Radial.Bnd.Column.not_small
#print axioms Rank41.Radial.Bnd.Column.hits_p
