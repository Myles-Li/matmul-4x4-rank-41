import ExtnInitial

/-! # Embedding the varying sections into the spaces of square responses -/

noncomputable section
namespace Rank41.Extn
open Module Matrix Rank41.Incidence

open Radial Motion Pencil Filter Topology
variable {n : ℕ} {r : Radial n} {b : V}


theorem interpolate {z : Grid n} {y : V} (h : Describes r y b z) (a : V) :
    ∃ M : Mat4, vecMul y M = 0 ∧ vecMul b M = 0 ∧
      ∀ i ∉ r.I, r.F.left i (vecMulVec a y) * z.1 i =
        r.F.right i M + r.A (vecMulVec a y) * z.2.1 i + r.N (vecMulVec a y) * z.2.2.1 i := by
  refine ⟨∑ j, a j • z.2.2.2 j,?_,?_,?_⟩
  · change atRow y _ = 0
    simp only [map_sum,map_smul,atRow_apply,h.2.2.1,smul_zero,Finset.sum_const_zero]
  · change atRow b _ = 0
    simp only [map_sum,map_smul,atRow_apply,h.2.2.2,smul_zero,Finset.sum_const_zero]
  intro i hi
  have p : ∑ j, a j • coordinate j = a := by
    funext j
    simp [coordinate,Finset.sum_apply,Pi.single_apply]
  have g : vecMulVec a y = ∑ j, a j • vecMulVec (coordinate j) y := by
    simpa only [map_sum,map_smul,colOuter_apply] using (congrArg (colOuter y) p).symm
  rw [g]
  simp only [map_sum,map_smul,Finset.sum_mul,← Finset.sum_add_distrib,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro j _
  linear_combination a j * h.2.1 j i hi

def restore (r : Radial n) : Words n →ₗ[ℂ] Words n :=
  LinearMap.pi fun i => (r.F.left i r.X) • LinearMap.proj i

theorem restored_thin {t : ℂ} (w : Words n)
    (m : w ∈ solutions r (r.y+t • b) b) : restore r w ∈ active r ∧ ∀ x, tilt r b t x = 0 →
      diagonal (reads r b) (restore r w) x ∈ r.thin b := by
  obtain ⟨z,h,rfl⟩ := m
  refine ⟨?_,?_⟩
  · intro i hi
    change r.F.left i r.X * z.1 i = 0
    rw [r.silent _ hi,zero_mul]
  intro x hx
  obtain ⟨M,k,o,v⟩ := interpolate (model_iff.mp h) (rho r b x)
  rw [add_vecMul,smul_vecMul,o,smul_zero,add_zero] at k
  have p : diagonal (reads r b) (restore r (firstGrid n z)) x = send r.F r.X M := by
    funext i
    rw [diagonal_apply,reads_apply,send_apply]
    change r.F.left i r.X * z.1 i * _ = _
    by_cases hi : i ∈ r.I
    · rw [r.silent _ hi,zero_mul,zero_mul,zero_mul]
    have s := v i hi
    obtain ⟨ay,ny⟩ := off_tilt r b hx
    rw [ay,ny,zero_mul,zero_mul,add_zero,add_zero] at s
    rw [panel_tilt r b hx,mul_assoc,mul_comm (z.1 i),s]
  rw [p]
  refine ⟨⟨_,k,rfl⟩,LinearMap.mem_ker.mpr ?_⟩
  change vecMul b (r.splitWord (send r.F r.X M)) = 0
  rw [r.splitWord_eq,o]

theorem restored {t : ℂ} (g : r.Covered) (w : Words n)
    (m : w ∈ solutions r (r.y+t • b) b) : restore r w ∈ moving r b t := by
  obtain ⟨a,h⟩ := restored_thin w m
  exact ⟨a,fun x hx => energy_thin g (h x hx)⟩

theorem embed_count {t : ℂ} (g : r.Covered) :
    finrank ℂ (solutions r (r.y+t • b) b) ≤ finrank ℂ (moving r b t) := by
  let S := solutions r (r.y+t • b) b
  let L := ((restore r).domRestrict S).codRestrict (moving r b t) (fun w => restored g _ w.property)
  apply LinearMap.finrank_le_finrank_of_injective (f := L)
  apply (injective_iff_map_eq_zero _).mpr
  intro w e
  apply Subtype.ext
  funext i
  by_cases h : i ∈ r.I
  · obtain ⟨z,hz,k⟩ := w.property
    rw [← k]
    exact (model_iff.mp hz).1 i h
  exact (mul_eq_zero.mp (show r.F.left i r.X * w.val i = 0 from
    congrFun (congrArg Subtype.val e) i)).resolve_left (r.active_nonzero _ h)

end Rank41.Extn

#print axioms Rank41.Extn.embed_count
