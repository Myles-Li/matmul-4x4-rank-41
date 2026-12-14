import BndGraph
import ExtnFaithful

/-! # A detected column forces two dimensions of shared motion -/

noncomputable section
namespace Rank41.Radial.Bnd
open Module Matrix Rank41.Incidence Restriction Pencil

variable {r s : Radial 40} {z : perp s.y} {u v : V}

theorem qdir (m : r.Mirror s) : r.dir s.p = trMat s.P := by
  have ma : r.A (vecMulVec r.x s.p) = 0 := m.scores.1
  have mn : r.N (vecMulVec r.x s.p) = 0 := m.scores.2
  simp [dir,tangent,move,lift,ma,mn,P,Pencil.tr_outer,m.sy]

set_option maxHeartbeats 800000 in
theorem qrank {q t : V} (nt : t ≠ 0)
    (h : ∀ B : r.quiet q, r.shared q B = 0 → B.val.val *ᵥ t = 0) :
    2 ≤ finrank ℂ (LinearMap.range (r.shared q)) := by
  let : AddCommGroup (r.quiet q) := Module.addCommMonoidToAddCommGroup ℂ
  let L := (atCol t).comp (r.U.subtype.comp (r.quiet q).subtype)
  have low : 2 ≤ finrank ℂ (LinearMap.ker ((dotLeft r.y).prod (dotLeft q))) := by
    have k := ((dotLeft r.y).prod (dotLeft q)).finrank_range_add_finrank_ker
    have d := (LinearMap.range ((dotLeft r.y).prod (dotLeft q))).finrank_le
    rw [finrank_prod,finrank_self] at d
    rw [dimV] at k
    omega
  obtain ⟨w,hw⟩ := normalized_dot nt
  have sub : LinearMap.ker ((dotLeft r.y).prod (dotLeft q)) ≤ LinearMap.range L := by
    intro a ha
    have k : (r.y ⬝ᵥ a,q ⬝ᵥ a) = (0,0) := ha
    have u : vecMul r.y (vecMulVec a w) = 0 := by
      rw [vecMul_vecMulVec,show r.y ⬝ᵥ a = 0 from congrArg Prod.fst k,zero_smul]
    have v : vecMul q (vecMulVec a w) = 0 := by
      rw [vecMul_vecMulVec,show q ⬝ᵥ a = 0 from congrArg Prod.snd k,zero_smul]
    refine ⟨⟨⟨_,u⟩,v⟩,?_⟩
    change vecMulVec a w *ᵥ t = a
    rw [outer_apply,dotProduct_comm,hw,one_smul]
  exact (low.trans (Submodule.finrank_mono sub)).trans (rk_mono (a := r.shared q) (b := L) h)

namespace Column
variable {m : r.Mirror s} (a : Column m z u v)

theorem physical_q (x : a.sources) (e : a.first x = s.P) :
    r.Transfers (vecMulVec z.val u) (r.dir s.p) (a.second x) := by
  have k := a.vanishes x
  obtain ⟨D,hD⟩ := r.transfer_exists k
  have eq : D = a.second x := s.xinj
    ((r.transfer_word m hD (m.reverse.keep (loses x.val))).trans (a.word x).symm)
  rw [qdir m,← e,← eq]
  exact hD

theorem zero_iff (B : r.quiet s.p) (h : r.shared s.p B = 0) :
    r.rep s.p B.val ∈ r.both :=
  (Submodule.Quotient.mk_eq_zero r.both).mp h

theorem rawClass_apply (M : s.allowed z) (w : r.S) :
    rawClass r z u M w = pairing (vecMulVec z.val u) (r.decode (trMat M.val) w.val) := rfl

theorem rep_value (r : Radial 40) (b : V) (B : r.U) :
    (r.rep b B).val = r.raw b B.val := rfl

include a in
theorem transfer_zero_shared {b : V} (B : r.U) (h : r.rep b B ∈ r.both)
    (hb : vecMul b B.val = 0) (M : s.allowed z) (D : Mat4)
    (tr : r.Transfers (vecMulVec z.val u) (r.dir b) D) :
    pairing B.val (M.val * D) = 0 := by
  have k := LinearMap.mem_ker.mp (a.factors M h)
  rw [rawClass_apply,rep_value,raw,LinearMap.sub_apply,LinearMap.comp_apply,correction,LinearMap.comp_apply,
    atRow_apply,hb,map_zero,map_zero,sub_zero,r.decode_exchange,
    ← tr _ (r.off_send (m.reverse.keep (loses M)) _),
    recover _ r.correct,pairing_shift] at k
  exact k

theorem quiet_zero (x : a.sources) (e : a.first x = s.P)
    (B : r.quiet s.p) (h : r.shared s.p B = 0) (M : s.allowed z) :
    pairing B.val.val (M.val * a.second x) = 0 :=
  a.transfer_zero_shared B.val (zero_iff B h) B.property M _ (a.physical_q x e)

theorem shared_rank (x : a.sources) (e : a.first x = s.P) (no : ¬s.HasPair) :
    2 ≤ finrank ℂ (LinearMap.range (r.shared s.p)) := by
  have nz : z ≠ 0 := fun h => a.nz (congrArg Subtype.val h)
  obtain ⟨w,hw⟩ : ∃ w, a.second x *ᵥ w ∉ ray z.val := by
    by_contra! bad
    obtain ⟨d,hd⟩ := Extn.single_column s nz bad
    have l := a.word x
    rw [e,hd] at l
    exact no ⟨_,_,_,nz,a.nu,l⟩
  obtain ⟨b,bz,bt⟩ := independent_test hw
  let t := vecMul b (a.second x)
  have nt : t ≠ 0 := by
    intro k
    rw [dotProduct_mulVec,show vecMul b (a.second x) = 0 from k,zero_dotProduct] at bt
    exact zero_ne_one bt
  apply qrank nt
  intro B h
  apply dot_tests
  intro y
  have f : s.surface b y ∈ s.allowed z :=
    (s.allowed_iff _).mpr ⟨by rw [s.surface_at,bz,zero_smul],s.surface_off m.back.cov _ _⟩
  have k := a.quiet_zero x e B h ⟨_,f⟩
  change pairing B.val.val (s.surface b y * a.second x) = 0 at k
  rw [s.surface_mul _ _ _ (a.off x),pairing_outer] at k
  exact k

end Column
end Rank41.Radial.Bnd

#print axioms Rank41.Radial.Bnd.Column.shared_rank
