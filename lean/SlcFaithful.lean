import SlcResponse
import ExtnFaithful

/-! # Faithful words on the line inside the selected hyperplane -/

noncomputable section
namespace Rank41.Slc.Section
open Module Matrix Rank41.Incidence Motion Extn Radial Pencil Twv

variable {n : ℕ} {r : Radial n} (s : Section r)

theorem kills_blind {S : Set (Fin n)} (p : s.P.p ∈ r.allBlind S)
    {M : Mat4} (a : ∀ k ∉ S, r.F.left k M = 0) {B : Mat4}
    (nb : B ≠ 0) (e : send r.F M B = 0) : M = 0 := by
  have top : r.allBlind S = ⊤ := Submodule.eq_of_le_of_finrank_le le_top
    (by rw [finrank_top,perp_dim r.g.toFrame.right_ne]; exact s.P.visible S p)
  have z : restrictY r.y M = 0 := LinearMap.ext fun w =>
    (show w ∈ r.allBlind S by rw [top]; trivial) _ a
  have k : (⟨M,e⟩ : unseen r.F B) = 0 := by
    apply unseen_injective r.correct r.yv r.g.detects nb
    rw [map_zero]
    exact z
  exact congrArg Subtype.val k

theorem pure_inj {v : V} (nv : v ≠ 0) {M : Mat4}
    (e : send r.F M (vecMulVec s.p v) = 0) : M = 0 := by
  apply s.kills_blind (blind_mem r.F r.y r.correct s.P.p nv) _ (vecMulVec_ne_zero s.np nv) e
  intro i hi
  exact (mul_eq_zero.mp (congrFun e i)).resolve_right hi

theorem acts {M : Mat4} (m : OpenSlot r.F r.i r.j M) {B : r.pairSpace}
    {w : Words n} (two : r.I.card = 2) (e : w = divide r B.val)
    (h : Twv.diag r.F M w = 0) :
    send r.F M B.val = 0 ∧ send r.F M (r.mate B) = 0 := by
  have b : send r.F M B.val = 0 := by
    rw [← diag_record m,← divide_at r two,← e,commute,h,map_zero]
  have k : send r.F M (r.mate B) = 0 := by
    funext i
    by_cases a : r.F.left i r.X = 0
    · rw [send_apply,r.covers two _ m.1 m.2 _ a,zero_mul]
      rfl
    apply mul_left_cancel₀ a
    have f := congrFun (r.mate_eq B) i
    simp only [send_apply] at f
    rw [send_apply,mul_left_comm,f,mul_left_comm,← send_apply,b,Pi.zero_apply,mul_zero,mul_zero]
  exact ⟨b,k⟩

theorem plane_inj (two : r.I.card = 2) (np : ¬r.HasPair) {b : V}
    (fb : FreeRow r.y b) (bp : b ⬝ᵥ s.p = 0) {M : Mat4}
    (m : M ∈ s.L) (h : Twv.diag r.F M (s.f.A r.y b).1 = 0) : M = 0 := by
  have k : Fits r b (s.f.A r.y b) :=
    ⟨(s.f.section_mem _ _).1,(fun a => s.f.zero_left _ _ _),(s.f.section_mem _ _).2⟩
  obtain ⟨B,hB,e⟩ := from_data r two k
  have nb : B ≠ 0 := by
    intro t
    apply free_row_iff.mp fb
    apply s.f.inj.le
    change s.f.A r.y b = 0
    rw [e,t,Submodule.coe_zero,map_zero,map_zero]
  let S := {i | (s.f.A r.y b).1 i = 0 ∧ i ≠ r.i ∧ i ≠ r.j}
  have nz (i) : i = r.i ∨ i = r.j → i ∉ S := by
    rintro (rfl|rfl) u
    · exact u.2.1 rfl
    exact u.2.2 rfl
  have v : (s.f.A r.y b).1 = divide r B.val := congrArg Prod.fst e
  have a : ∀ i ∉ S, r.F.left i M = 0 := by
    intro i hi
    by_cases g : i = r.i ∨ i = r.j
    · exact g.elim (fun l => l.symm ▸ ((space_mem _).mp m).1.1)
        (fun l => l.symm ▸ ((space_mem _).mp m).1.2)
    exact (mul_eq_zero.mp (congrFun h i)).resolve_right
      (fun u => hi ⟨u,fun f => g (.inl f),fun f => g (.inr f)⟩)
  apply s.kills_blind _ a (show B.val ≠ 0 from fun w => nb (Subtype.ext w))
    (acts ((space_mem _).mp m).1 two v h).1
  intro N hn
  have l : Twv.diag r.F N (s.f.A r.y b).1 = 0 := by
    funext i
    change r.F.left i N * (s.f.A r.y b).1 i = 0
    by_cases x : i ∈ S
    · rw [x.1,mul_zero]
    rw [hn i x,zero_mul]
  obtain ⟨f,g⟩ := acts ⟨hn r.i (nz _ (.inl rfl)),hn r.j (nz _ (.inr rfl))⟩ two v l
  have x := recover r.F r.correct N B.val
  have y := recover r.F r.correct N (r.mate B)
  rw [f,map_zero] at x
  rw [g,map_zero] at y
  change N *ᵥ s.p = 0
  funext i
  have o : N.row i ∈ normalSpace r.y b := by
    by_contra h
    apply nb
    apply transverse_zero r np fb (normal_iff.mpr h) hB
    exact r.onPlane_iff.mpr ⟨congrArg (fun K : Mat4 => K.row i) x.symm,
      congrArg (fun K : Mat4 => K.row i) y.symm⟩
  obtain ⟨u,hu,w,hw,eq⟩ := Submodule.mem_sup.mp o
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hu
  obtain ⟨d,rfl⟩ := Submodule.mem_span_singleton.mp hw
  change (N.row i) ⬝ᵥ s.p = 0
  rw [← eq,add_dotProduct,smul_dotProduct,smul_dotProduct,s.yp,bp,smul_zero,smul_zero,zero_add]

theorem line_inj (two : r.I.card = 2) (np : ¬r.HasPair)
    {q : V} (qy : r.y ⬝ᵥ q = 0) (qp : q ∉ ray s.p) {M : Mat4}
    (m : M ∈ s.L) (h : Twv.diag r.F M (s.word q) = 0) : M = 0 := by
  let d := (s.c ⬝ᵥ q) • s.b - (s.b ⬝ᵥ q) • s.c
  have f : FreeRow r.y d := by
    obtain ⟨u,v,yu,yv,bu,bv,cu,cv⟩ := s.duals
    by_contra no
    apply qp
    apply s.all_axes qy
    · by_contra ne
      exact no ⟨v,yv,by simpa [d,sub_dotProduct,smul_dotProduct,bv,cv]⟩
    by_contra ne
    exact no ⟨u,yu,by simpa [d,sub_dotProduct,smul_dotProduct,bu,cu]⟩
  have dp : d ⬝ᵥ s.p = 0 := by simp [d,sub_dotProduct,smul_dotProduct,s.bp,s.cp]
  have e : s.word q = (s.f.A r.y d).1 := by
    change (s.theta q).1 = _
    rw [s.theta_eq,qy,zero_smul,add_zero,s.f.alt s.c r.y,smul_neg,add_comm,
      ← sub_eq_add_neg,← map_smul,← map_smul,← map_sub]
  rw [e] at h
  exact s.plane_inj two np f dp m h

end Rank41.Slc.Section

#print axioms Rank41.Slc.Section.line_inj
#print axioms Rank41.Slc.Section.pure_inj
