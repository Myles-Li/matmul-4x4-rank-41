import LastAxis
import NormalSpace
import ExtnTarget

/-! # Lines of planes on which every multiplier is faithful -/

noncomputable section
namespace Rank41.Extn
open Module Matrix Rank41.Incidence Radial Motion Pencil Filter
variable {n : ℕ} (r : Radial n)

theorem single_column {M : Mat4} {z : perp r.y} (nz : z ≠ 0)
    (h : ∀ w, M *ᵥ w ∈ ray z.val) : ∃ t, M = vecMulVec z.val t := by
  obtain ⟨c,hc⟩ := normalized_dot (show z.val ≠ 0 from fun h => nz (Subtype.ext h))
  refine ⟨vecMul c M,Matrix.mulVec_injective ?_⟩
  funext w
  obtain ⟨a,e⟩ := Submodule.mem_span_singleton.mp (h w)
  rw [outer_apply,← dotProduct_mulVec,← e,dotProduct_smul,dotProduct_comm c z.val,
    hc,smul_eq_mul,mul_one]

theorem transverse_zero (p : ¬r.HasPair) {b c : V} (fb : FreeRow r.y b)
    (tr : normalPair r.y b c) {B : r.pairSpace}
    (hb : B ∈ r.onPlane b) (hc : B ∈ r.onPlane c) : B = 0 := by
  by_contra nb
  have nz : B.val ≠ 0 := fun e => nb (Subtype.ext e)
  obtain ⟨v,nv⟩ : ∃ v, B.val *ᵥ v ≠ 0 := by
    by_contra! no
    exact nz (Matrix.mulVec_injective (funext fun w => (no w).trans (zero_mulVec w).symm))
  obtain ⟨h,k⟩ := r.pair_rows (r.mate_eq B)
  let z : perp r.y := ⟨B.val *ᵥ v,hitsY h v⟩
  have z0 : z ≠ 0 := fun e => nv (congrArg Subtype.val e)
  obtain ⟨b₁,b₂⟩ := r.onPlane_iff.mp hb
  obtain ⟨c₁,c₂⟩ := r.onPlane_iff.mp hc
  have line (M : Mat4) (yM : vecMul r.y M = 0)
      (bM : vecMul b M = 0) (cM : vecMul c M = 0) : ∃ u, M = vecMulVec z.val u := by
    apply single_column r z0
    intro w
    obtain ⟨t,e⟩ := Submodule.mem_span_singleton.mp (common_column r.g.toFrame.right_ne
      fb tr z0 (hitsY b₁ v) (hitsY c₁ v) (z := ⟨M *ᵥ w,hitsY yM w⟩) (hitsY bM w) (hitsY cM w))
    exact Submodule.mem_span_singleton.mpr ⟨t,congrArg Subtype.val e⟩
  obtain ⟨u,hu⟩ := line B.val h b₁ c₁
  obtain ⟨w,hw⟩ := line (r.mate B) k b₂ c₂
  have nu : u ≠ 0 := by rintro rfl; exact nz (hu.trans (vecMulVec_zero _))
  exact p ⟨z,u,w,z0,nu,by unfold Aligned; rw [← hu,← hw,r.mate_eq]⟩

abbrev firstDomain := LinearMap.ker r.A ⊓ LinearMap.ker r.N

def product : ↥(firstDomain r) →ₗ[ℂ] r.pairSpace →ₗ[ℂ] Words n where
  toFun M := (send r.F M.val).domRestrict r.pairSpace
  map_add' M N := LinearMap.ext fun B => send_add r.F M.val N.val B.val
  map_smul' a M := LinearMap.ext fun B => send_smul r.F a M.val B.val

def hasNormal (s : Set (Fin n)) (b : V) :=
  FreeRow r.y b ∧ ∀ B : r.pairSpace, dark r.F B.val = s → B ∈ r.onPlane b

theorem lost_support (g : r.Covered) {M : firstDomain r} {B : r.pairSpace}
    (nm : M ≠ 0) (nb : B ≠ 0) (h : product r M B = 0) :
    ∃ b, hasNormal r (dark r.F B.val) b := by
  have ny : restrictY r.y M.val ≠ 0 := by
    intro e
    have i := unseen_injective r.correct r.yv r.g.detects
      (show B.val ≠ 0 from fun q => nb (Subtype.ext q))
    have t : (⟨M.val,h⟩ : unseen r.F B.val) = 0 := by
      apply i
      rw [map_zero]
      exact e
    exact nm (Subtype.ext (congrArg (fun w : unseen r.F B.val => w.val) t))
  obtain ⟨z,nz⟩ : ∃ z, restrictY r.y M.val z ≠ 0 := by
    by_contra! no
    exact ny (LinearMap.ext no)
  obtain ⟨i,hi⟩ := Function.ne_iff.mp nz
  refine ⟨M.val.row i,⟨z.val,z.property,hi⟩,?_⟩
  intro C e
  have eq : send r.F M.val C.val = 0 := by
    funext k
    by_cases j : r.F.right k C.val = 0
    · rw [send_apply,j,mul_zero]; rfl
    have l : r.F.right k B.val ≠ 0 := fun eq =>
      j (show k ∈ dark r.F C.val by rw [e]; exact eq)
    rw [send_apply,(mul_eq_zero.mp (congrFun h k)).resolve_right l,zero_mul]
    rfl
  have f := recover r.F r.correct M.val C.val
  have d := r.exchange_pair (r.mate_eq C) M.val (g _ M.property.1 M.property.2)
  rw [eq,map_zero] at f d
  exact r.onPlane_iff.mpr ⟨congrArg (fun a : Mat4 => a.row i) f.symm,
    congrArg (fun a : Mat4 => a.row i) d.symm⟩

def Entire (b : V) :=
  ∀ M : firstDomain r, M ≠ 0 → ∀ B : r.pairSpace, B ≠ 0 → B ∈ r.onPlane b →
    product r M B ≠ 0

theorem faithful_line (g : r.Covered) (p : ¬ r.HasPair) {P : V → Prop} (h : General P) :
    ∃ a b, P b ∧ FreeRow r.y b ∧ normalPair r.y b a ∧ Entire r b ∧
      ∀ t : ℂ, Entire r (a+t • b) := by
  classical
  let I := {s : Set (Fin n) // ∃ b, hasNormal r s b}
  choose q hq using fun s : I => s.property
  let S : Option I → Submodule ℂ V
    | none => ray r.y
    | some i => normalSpace r.y (q i)
  have d (i) : finrank ℂ (S i) ≤ 2 := by
    cases i with
    | none => exact (dim_ray _).trans (by decide)
    | some i => exact dim_plane _ _
  obtain ⟨b,hb,mb⟩ := (h.avoid S (fun i e => by
    have l := d i
    rw [e,finrank_top,dimV] at l
    contradiction)).1
  let T (i) := S i ⊔ ray b
  obtain ⟨a,ma⟩ := Submodule.exists_forall_notMem_of_forall_ne_top T (fun i e => by
    have l := ((S i).finrank_add_le_finrank_add_finrank (ray b)).trans
      (Nat.add_le_add (d i) (dim_ray _))
    change finrank ℂ (T i) ≤ 2 + 1 at l
    rw [e,finrank_top,dimV] at l
    contradiction)
  have k (w : V) (mw : ∀ i, w ∉ S i) : Entire r w := by
    intro M nm B nb hB e
    let j : I := ⟨_,lost_support r g nm nb e⟩
    exact nb (transverse_zero r p (hq j).1 (normal_iff.mpr (mw (some j))) ((hq j).2 B rfl) hB)
  refine ⟨a,b,hb,free_row_iff.mpr (mb none),normal_iff.mpr (ma none),k b mb,?_⟩
  intro t
  apply k
  intro i m
  have n : t • b ∈ ray b := Submodule.mem_span_singleton.mpr ⟨_,rfl⟩
  exact ma i (by
    have l : (a + t • b) - t • b ∈ T i := (T i).sub_mem (Submodule.mem_sup_left m)
      (Submodule.mem_sup_right n)
    rwa [add_sub_cancel_right] at l)

end Rank41.Extn

#print axioms Rank41.Extn.faithful_line
