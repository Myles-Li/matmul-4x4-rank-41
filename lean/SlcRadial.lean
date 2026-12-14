import SlcLinear
import TernaryPencil
import MovingLimit

/-! # A linear family of paired inputs when every square slice is singular -/

noncomputable section
namespace Rank41.Slc
open Module Matrix Rank41.Incidence Motion Extn Radial Pencil

variable {n : ℕ} (r : Radial n)

theorem small_image (np : ¬ r.HasPair) (L : Submodule ℂ r.pairSpace)
    (S : Submodule ℂ r.E) (small : finrank ℂ S ≤ 2)
    (sub : ∀ c, L ≤ S.comap (r.slice c)) : finrank ℂ L ≤ 2 := by
  let : AddCommGroup S := Module.addCommMonoidToAddCommGroup ℂ
  let G := Fin 3 → ↥S
  let m : L →ₗ[ℂ] G := LinearMap.pi fun i =>
    ((r.slice (r.basis i).val).domRestrict L).codRestrict S (fun x => sub _ x.property)
  have inj : Function.Injective m := by
    intro x y e
    apply Subtype.ext
    apply r.placed_inj
    exact funext fun i => congrArg Subtype.val (congrFun e i)
  let D := LinearMap.range m
  let P (z : perp r.y) : S →ₗ[ℂ] (G ⧸ D) :=
    D.mkQ.comp (LinearMap.pi fun i => (z.val ⬝ᵥ (r.basis i).val) • LinearMap.id)
  have pinj (z : perp r.y) (nz : z ≠ 0) : Function.Injective (P z) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x e
    obtain ⟨u,hu⟩ := (Submodule.Quotient.mk_eq_zero D).mp e
    have cut : r.cut z x.val = 0 := by
      apply (Submodule.Quotient.mk_eq_zero _).mpr
      exact ⟨u.val,funext fun i => congrArg Subtype.val (congrFun hu i)⟩
    by_contra nx
    exact np ⟨z,_,_,nz,r.first_ne nz (fun h => nx (Subtype.ext h)) cut,r.cut_zero cut⟩
  have lin (a b : perp r.y) (t : ℂ) (u : S) : P (b - t • a) u = P b u - t • P a u := by
    unfold P
    simp only [LinearMap.comp_apply]
    rw [← map_smul D.mkQ,← map_sub D.mkQ]
    congr 1
    apply eq_sub_iff_add_eq.mpr
    funext i
    change ((b.val - t • a.val) ⬝ᵥ (r.basis i).val) • u +
      t • ((a.val ⬝ᵥ (r.basis i).val) • u) = (b.val ⬝ᵥ (r.basis i).val) • u
    rw [sub_dotProduct,smul_dotProduct,smul_eq_mul,← mul_smul,← add_smul,sub_add_cancel]
  have k := D.finrank_quotient_add_finrank
  have d : finrank ℂ G = 3 * finrank ℂ S := by simp [G,Module.finrank_pi_fintype]
  have q : finrank ℂ D = finrank ℂ L := LinearMap.finrank_range_of_inj inj
  by_cases pos : 0 < finrank ℂ S
  · have b := LinearPencil.three_inputs P lin pinj pos (perp_dim r.g.toFrame.right_ne)
    omega
  omega

theorem kernel_small (g : r.Covered) (sm : finrank ℂ r.simult = 12)
    {b : V} (p : r.Moving b) : finrank ℂ (r.onPlane b) ≤ 1 := by
  by_contra! bad
  obtain ⟨u,hu,nu⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (show r.onPlane b ≠ ⊥ by
    intro e
    rw [e,finrank_bot] at bad
    contradiction)
  apply r.no_physical g (by omega) p bad hu nu
  apply LinearMap.ext
  intro a
  have m := r.shot_simult g hu (show r.shot b u (a,0,0) ∈ _ from ⟨_,rfl⟩)
  rw [Twv.full_kernel sm] at m
  have h : r.realWords.mkQ (r.shot b u (a,0,0)) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr m
  rw [r.shot_family] at h
  exact h

theorem singular_family (g : r.Covered) (np : ¬ r.HasPair) (sm : finrank ℂ r.simult = 12)
    (d : finrank ℂ r.pairSpace = finrank ℂ r.E) (k : finrank ℂ r.pairSpace ≤ 4)
    (all : (⨆ b, LinearMap.range (r.slice b)) = ⊤)
    (bad : ∀ b, ¬ Function.Bijective (r.slice b)) :
    ∃ D : V →ₗ[ℂ] r.pairSpace, LinearMap.ker D = line r.y ∧ ∀ c, D c ∈ r.onPlane c := by
  have no (b) : ¬ Function.Injective (r.slice b) :=
    fun h => bad b ⟨h,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank d).mp h⟩
  obtain ⟨b,_,m⟩ := r.moving_choice general_all
  have ne : r.onPlane b ≠ ⊥ := fun h => no b (LinearMap.ker_eq_bot.mp h)
  obtain ⟨u,hu,nu⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
  have eq : r.onPlane b = line u :=
    (Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hu)
      (by rw [finrank_span_singleton nu]; exact kernel_small r g sm m)).symm
  obtain ⟨G,sec⟩ := choose_section (r.slice b)
  let p : Net r.pairSpace r.E :=
    ⟨r.pairedGrid.flip,b,r.y,u,G,k,d,m.good,r.g.toFrame.right_ne,
      LinearMap.ext (r.grid_y),nu,eq,sec,all,no,
      fun _ h => Twv.grid_rank np h,small_image r np⟩
  exact p.linear

end Rank41.Slc

#print axioms Rank41.Slc.small_image
#print axioms Rank41.Slc.singular_family
