import SlcPoint

/-! # Coordinates on a ten-dimensional section of the first slot -/

noncomputable section
namespace Rank41.Slc
open Module Matrix Rank41.Incidence Motion Extn Radial Pencil Twv

variable {n : ℕ} {r : Radial n}

structure Section (r : Radial n) where
  f : Family r
  P : Point r
  b : V
  c : V
  bp : b ⬝ᵥ P.p.val = 0
  cp : c ⬝ᵥ P.p.val = 0
  fb : FreeRow r.y b
  tr : normalPair r.y b c

theorem section_exists (f : Family r) (P : Point r) : Nonempty (Section r) := by
  have d := perp_dim (show P.p.val ≠ 0 from fun e => P.nonzero (Subtype.ext e))
  have k (S : Submodule ℂ V) (h : finrank ℂ S ≤ 2) :
      ∃ b, b ⬝ᵥ P.p.val = 0 ∧ b ∉ S := by
    by_contra! bad
    have le : perp P.p.val ≤ S := fun w hw => bad w
      ((dotProduct_comm w P.p.val).trans hw)
    exact Nat.not_le_of_lt (show 2 < 3 by decide) (d.ge.trans ((Submodule.finrank_mono le).trans h))
  obtain ⟨b,bp,fb⟩ := k _ ((dim_ray r.y).trans (by decide : 1 ≤ 2))
  obtain ⟨c,cp,tr⟩ := k _ (dim_plane r.y b)
  exact ⟨⟨f,P,b,c,bp,cp,free_row_iff.mpr fb,normal_iff.mpr tr⟩⟩

namespace Section
variable (s : Section r)

abbrev p := s.P.p.val
abbrev L := spaceAt r s.p

theorem np : s.p ≠ 0 := fun h => s.P.nonzero (Subtype.ext h)
theorem yp : r.y ⬝ᵥ s.p = 0 := s.P.p.property

theorem all_axes {q : V} (a : r.y ⬝ᵥ q = 0) (b : s.b ⬝ᵥ q = 0) (c : s.c ⬝ᵥ q = 0) :
    q ∈ ray s.p := by
  obtain ⟨t,e⟩ := Submodule.mem_span_singleton.mp (common_column r.g.toFrame.right_ne
    s.fb s.tr s.P.nonzero s.bp s.cp (z := ⟨q,a⟩) b c)
  exact Submodule.mem_span_singleton.mpr ⟨t,congrArg Subtype.val e⟩

theorem duals : ∃ u v, r.y ⬝ᵥ u = 0 ∧ r.y ⬝ᵥ v = 0 ∧ s.b ⬝ᵥ u = 1 ∧
    s.b ⬝ᵥ v = 0 ∧ s.c ⬝ᵥ u = 0 ∧ s.c ⬝ᵥ v = 1 := by
  obtain ⟨x,yx,nx⟩ := s.fb
  obtain ⟨z,yz,bz,nz⟩ := s.tr
  let v := (s.c ⬝ᵥ z)⁻¹ • z
  let w := (s.b ⬝ᵥ x)⁻¹ • x
  have cv : s.c ⬝ᵥ v = 1 := by simp [v,dotProduct_smul,nz]
  have bw : s.b ⬝ᵥ w = 1 := by simp [w,dotProduct_smul,nx]
  have yv : r.y ⬝ᵥ v = 0 := by simp [v,dotProduct_smul,yz]
  have yw : r.y ⬝ᵥ w = 0 := by simp [w,dotProduct_smul,yx]
  have bv : s.b ⬝ᵥ v = 0 := by simp [v,dotProduct_smul,bz]
  refine ⟨w - (s.c ⬝ᵥ w) • v,v,?_,yv,?_,bv,?_,cv⟩ <;>
    simp [dotProduct_sub,dotProduct_smul,yw,yv,bv,bw,cv]

theorem decompose {M : Mat4} (h : M ∈ s.L) :
    ∃ a d e : V, M = vecMulVec a s.b + vecMulVec d s.c + vecMulVec e r.y := by
  obtain ⟨u,v,yu,yv,bu,bv,cu,cv⟩ := s.duals
  let N := M - vecMulVec (M *ᵥ u) s.b - vecMulVec (M *ᵥ v) s.c
  have k : restrictY r.y N = 0 := by
    apply LinearMap.ext
    intro w
    let t := w.val - (s.b ⬝ᵥ w.val) • u - (s.c ⬝ᵥ w.val) • v
    have a : t ∈ ray s.p := by
      apply s.all_axes <;>
        simp [t,dotProduct_sub,dotProduct_smul,yu,yv,bu,bv,cu,cv,
          show r.y ⬝ᵥ w.val = 0 from w.property]
    obtain ⟨z,e⟩ := Submodule.mem_span_singleton.mp a
    have q : M *ᵥ t = 0 := by rw [← e,mulVec_smul,((space_mem _).mp h).2,smul_zero]
    change N *ᵥ w.val = 0
    simpa only [t,N,sub_mulVec,outer_apply,mulVec_sub,mulVec_smul] using q
  have e := recover_outer r.yv k
  refine ⟨M *ᵥ u,M *ᵥ v,N *ᵥ r.v,?_⟩
  rw [← e]
  unfold N
  abel

theorem X_mem : r.X ∈ s.L :=
  (space_mem _).mpr ⟨X_open r,by rw [outer_apply,s.yp,zero_smul]⟩

theorem P_mem : r.P ∈ s.L :=
  (space_mem _).mpr ⟨P_open r,by rw [outer_apply,s.yp,zero_smul]⟩

theorem surface_mem {a : V} (ha : a ⬝ᵥ s.p = 0) (u : V) : r.surface a u ∈ s.L := by
  refine (space_mem _).mpr ⟨⟨r.adjust_A _,r.adjust_N _⟩,?_⟩
  simp [surface_apply,adjust_eq,sub_mulVec,smul_mulVec,outer_apply,ha,s.yp]

theorem split {M : Mat4} (h : M ∈ s.L) :
    ∃ a d e : V, M = r.surface s.b a + r.surface s.c d + vecMulVec e r.y := by
  obtain ⟨a,d,e,k⟩ := s.decompose h
  let B := vecMulVec a s.b
  let C := vecMulVec d s.c
  refine ⟨a,d,e + (r.A B • r.d + r.N B • r.e) + (r.A C • r.d + r.N C • r.e),?_⟩
  rw [k,surface_apply,surface_apply,adjust_eq,adjust_eq]
  simp only [add_vecMulVec,smul_vecMulVec,B,C]
  abel

theorem lower : 10 ≤ finrank ℂ s.L := space_lower _ _

theorem faithful {q : V} (nq : q ∉ ray s.p) :
    Function.Surjective ((atCol q).domRestrict s.L) := s.P.onto q nq

end Section
end Rank41.Slc

#print axioms Rank41.Slc.section_exists
#print axioms Rank41.Slc.Section.decompose
