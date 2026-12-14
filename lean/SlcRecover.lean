import SlcSquares

/-! # Recovery of the mixed products and the row-kernel contribution -/

noncomputable section
namespace Rank41.Slc
open Module Matrix Rank41.Incidence Motion Extn Radial Pencil Twv

variable {n : ℕ} {r : Radial n} {s : Section r}

abbrev weights (r : Radial n) : Mat4 →ₗ[ℂ] Words n := LinearMap.pi r.F.left

def pairWeight (N : Mat4) := (Twv.diag r.F N).comp (weights r)

theorem pair_eq (r : Radial n) (M N : Mat4) (w : Words n) :
    filterWord (pairWeight (r := r) N M) w = Twv.diag r.F N (Twv.diag r.F M w) :=
  funext fun _ => mul_assoc _ _ _

theorem off_pair (g : r.Covered) {M : Mat4} (m : M ∈ s.L) (N : Mat4) :
    pairWeight (r := r) N M ∈ supportedOff r.I := by
  apply (Rank41.off_iff _ _).mpr
  intro i hi
  change r.F.left i N * r.F.left i M = 0
  have a := ((space_mem _).mp m).1
  rw [g M a.1 a.2 i (r.silent _ hi),mul_zero]

namespace Section
variable (s : Section r)

def measured (w : Words n) : V →ₗ[ℂ] Mat4 :=
  (out r.F).comp ((filterWord w).comp s.word)

def collect : Words n →ₗ[ℂ] ArraySpace where
  toFun w := assemble (s.measured w)
  map_add' u w := by
    apply LinearMap.ext
    intro x
    apply Matrix.mulVec_injective
    funext q
    have e (v : Words n) : filterWord (u + w) v = filterWord u v + filterWord w v := by
      funext i; simp [filter_eq,add_mul]
    simp only [LinearMap.add_apply,add_mulVec,assemble_eq,measured,LinearMap.comp_apply,
      e,map_add]
  map_smul' a u := by
    apply LinearMap.ext
    intro x
    apply Matrix.mulVec_injective
    funext q
    have e (v : Words n) : filterWord (a • u) v = a • filterWord u v := by
      funext i; simp [filter_eq,mul_assoc]
    simp only [LinearMap.smul_apply,smul_mulVec,assemble_eq,measured,LinearMap.comp_apply,
      e,map_smul,RingHom.id_apply]

abbrev recordSlot := s.collect.domRestrict (supportedOff r.I)

end Section

namespace Axes
variable (z : Axes s)

theorem read_products {M N : Mat4} (m : M ∈ s.L) (h : N ∈ s.L) :
    s.collect (pairWeight (r := r) N M) = piece M (z.R N) + piece N (z.R M) := by
  apply LinearMap.ext
  intro x
  apply Matrix.mulVec_injective
  funext q
  change assemble (s.measured _) x *ᵥ q = _
  rw [assemble_eq,Section.measured,LinearMap.comp_apply,LinearMap.comp_apply,pair_eq,
    z.square h m,add_mulVec,outer_apply,outer_apply,LinearMap.add_apply,piece_eq,piece_eq,
    add_mulVec,smul_mulVec,smul_mulVec,add_comm]

include z in
theorem range_lower (g : r.Covered) (two : r.I.card = 2) (np : ¬r.HasPair) :
    34 ≤ rk s.recordSlot := by
  let E : V ≃ₗ[ℂ] Test := LinearEquiv.ofFinrankEq _ _ (by simp [Test,Two,finrank_prod])
  let R (x : s.L) := E (z.R x.val)
  let F (x : s.L) := (piece x.val).comp E.symm.toLinearMap
  have sur : Function.Surjective R := E.surjective.comp (z.onto two np)
  have mix (M N : s.L) : F M (R N) + F N (R M) ∈ LinearMap.range s.recordSlot := by
    refine ⟨⟨_,off_pair g M.property N.val⟩,?_⟩
    change s.collect _ = piece M.val (E.symm (E _)) + piece N.val (E.symm (E _))
    rw [E.symm_apply_apply,E.symm_apply_apply]
    exact z.read_products M.property N.property
  obtain ⟨B,d,sub⟩ := alternating_loss R sur F (LinearMap.range s.recordSlot) mix
  have l := full (L := s.L) (B := B) (by
    intro M m u
    have w : piece M (E.symm (E u)) ∈ B := sub ⟨_,m⟩ (E u)
    rwa [E.symm_apply_apply] at w)
  have k : 4 * 10 ≤ rk s.recordSlot + 6 := (Nat.mul_le_mul_left 4 s.lower).trans (l.trans d)
  omega

include z in
theorem kernel_lower (g : r.Covered) (two : r.I.card = 2) (np : ¬r.HasPair) :
    6 ≤ finrank ℂ (LinearMap.ker s.recordSlot) := by
  obtain ⟨N,h⟩ := max_coordinate ((weights r).domRestrict z.W)
  let f := ((pairWeight (r := r) N.val).domRestrict z.W).codRestrict (supportedOff r.I)
    (fun M => off_pair g (s := s) M.property.1 N.val)
  have sub : LinearMap.range f ≤ LinearMap.ker s.recordSlot := by
    rintro _ ⟨M,rfl⟩
    change s.collect (pairWeight (r := r) N.val M.val) = 0
    rw [z.read_products M.property.1 N.property.1,show z.R N.val = 0 from N.property.2,
      show z.R M.val = 0 from M.property.2,map_zero,map_zero,zero_add]
  have inj : Function.Injective f := by
    apply (injective_iff_map_eq_zero _).mpr
    intro M e
    have u : send r.F M.val 1 = 0 := by
      funext i
      have a : r.F.left i N.val * r.F.left i M.val = 0 :=
        congrArg (fun w : supportedOff r.I => w.val i) e
      have m : r.F.left i M.val = 0 := (mul_eq_zero.mp a).elim (fun n => h _ n M) id
      rw [send_apply,m,zero_mul]
      rfl
    have k := recover r.F r.correct M.val 1
    rw [u,map_zero,Matrix.mul_one] at k
    exact Subtype.ext k.symm
  have d := Submodule.finrank_mono sub
  rw [LinearMap.finrank_range_of_inj inj] at d
  exact (z.W_dim two np).trans d

include z in
theorem bound (g : r.Covered) (two : r.I.card = 2) (np : ¬r.HasPair) : 42 ≤ n := by
  have a := z.range_lower g two np
  have b := z.kernel_lower g two np
  have k := s.recordSlot.finrank_range_add_finrank_ker
  have d := dim_off r.I
  rw [Fintype.card_fin,two] at d
  have q : 34 + 6 ≤ finrank ℂ (supportedOff r.I) := (Nat.add_le_add a b).trans_eq k
  exact (Nat.add_le_add_left q 2).trans_eq d

end Axes
end Rank41.Slc

#print axioms Rank41.Slc.Axes.bound
