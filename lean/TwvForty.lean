import TwvGain

/-! # The lower estimate on the span of polarized terms -/

noncomputable section
namespace Rank41.Twv
open Module Matrix Rank41.Incidence Rank41.Radial



theorem forty {L W : Submodule ℂ Mat4} {C D : Mat4} {S : Submodule ℂ ArraySpace}
    {ρ : Mat4 →ₗ[ℂ] PlaneRows} (h : Packed L C D ρ S)
    (p : StrongPencil C D) (sub : W ≤ L) (ker : W ≤ LinearMap.ker ρ)
    (q : finrank ℂ (L.map ρ) + finrank ℂ W = 14) (m : finrank ℂ W ≤ 8)
    (d : finrank ℂ W ≤ finrank ℂ (panel W C D)) (hi : 15 ≤ finrank ℂ (panel L C D)) :
    40 ≤ finrank ℂ S + finrank ℂ W := by
  have ub : finrank ℂ (L.map ρ) ≤ 8 := by
    apply (Submodule.finrank_le _).trans
    simp [PlaneRows,finrank_prod]
  have u := gain h (by omega) sub ker
  let k := finrank ℂ (panel W C D) + 4 - finrank ℂ W
  let j := finrank ℂ (panel W C D) + 8 - 2 * finrank ℂ W
  have v := mixed_cost (L := W) (k := k) (j := j) p
    (by unfold k j; omega) (by unfold k j; omega) (L.map ρ)
  unfold k j at v
  have lo : 6 ≤ finrank ℂ (L.map ρ) := by omega
  have cases : finrank ℂ (L.map ρ) = 6 ∨ finrank ℂ (L.map ρ) = 7 ∨
      finrank ℂ (L.map ρ) = 8 := by omega
  rcases cases with e|e|e <;> rw [e] at v <;> omega

namespace Basis
variable {n : ℕ} {r : Radial n} (b : Basis r)

theorem count_rows : finrank ℂ ((firstSlot r).map b.rows) + finrank ℂ b.W = 14 := by
  have eq : (firstSlot r).map b.rows = LinearMap.range (b.rows.domRestrict (firstSlot r)) := by
    ext v
    constructor
    · rintro ⟨M,hM,rfl⟩; exact ⟨⟨M,hM⟩,rfl⟩
    · rintro ⟨M,rfl⟩; exact ⟨M.val,M.property,rfl⟩
  have k : b.W = firstSlot r ⊓ LinearMap.ker b.rows := by
    ext M
    rw [b.W_mem,Submodule.mem_inf,LinearMap.mem_ker (f := b.rows),b.rows_zero]
  rw [eq,k,← first_dim r]
  exact restrict_count _ _

theorem cost (e : Eligible (entries r.A) (entries r.N)) {S : Submodule ℂ ArraySpace}
    (h : Packed (firstSlot r) b.C b.D b.rows S) : 40 ≤ finrank ℂ S + finrank ℂ b.W :=
  forty h b.high (fun _ w => w.1) (fun _ w => (b.rows_zero _).2 w.2)
    b.count_rows b.dimW b.panel_W (b.big_panel e)

end Basis

end Rank41.Twv

#print axioms Rank41.Twv.forty
#print axioms Rank41.Twv.Basis.cost
