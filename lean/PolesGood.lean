import PolesChoice

/-! # General columns in successive hyperplane sections -/

noncomputable section
namespace Rank41.Poles
open Module Matrix Rank41.Incidence Radial Motion Extn
variable {n : ℕ} {r : Radial n}


open Filter Pencil Restriction
open scoped Matrix.Norms.Elementwise

theorem first_section (F : Square ℂ (Fin n)) :
    ∃ L : V →ₗ[ℂ] V, (∀ y, y ⬝ᵥ L y = 0) ∧ ∃ y, Sharp F (L y) := by
  have g : General (Sharp F) := rank_general (Cub.reads F)
  obtain ⟨u,h,n⟩ := (g.avoid (fun _ : Unit => (⊥ : Submodule ℂ V))
    (fun _ => bot_ne_top)).1
  obtain ⟨L,a,v,k⟩ := through (D := ⊤) (by rw [finrank_top,dimV]; decide)
    (Submodule.mem_top : u ∈ (⊤ : Submodule ℂ V))
    (fun x => n () (x ▸ Submodule.zero_mem _))
  exact ⟨L,fun y => (a y).2,v,k.symm ▸ h⟩

def initial (F : Square ℂ (Fin n)) : V → Prop :=
  MaximalAt (fun s => (Cub.reads F s).comp (first_section F).choose)

theorem selectable (F : Square ℂ (Fin n)) : Selectable (initial F) :=
  choose_ranks _

theorem initial.some {F : Square ℂ (Fin n)} {y : V} (p : initial F y) :
    ∃ z ∈ perp y, Sharp F z := by
  obtain ⟨h,v,k⟩ := (first_section F).choose_spec
  exact ⟨_,h y,fun i x => (k i x).trans (p i v)⟩

theorem restrict_general {D : Submodule ℂ V} {P : V → Prop} (p : General P)
    (d : 2 ≤ finrank ℂ D) (h : ∃ z ∈ D, P z ∧ z ≠ 0) :
    ∃ Q : V → Prop, General Q ∧ ∀ y, Q y → ∃ z ∈ D ⊓ perp y, P z ∧ z ≠ 0 := by
  obtain ⟨z,m,u,nz⟩ := h
  obtain ⟨L,g,x,e⟩ := through d m nz
  let Q := fun y => P (L y) ∧ L y ≠ 0
  refine ⟨Q,⟨⟨x,by simp [Q,e,u,nz]⟩,?_⟩,fun y q => ⟨_,g y,q⟩⟩
  intro y hy v
  have k : General (fun z => z ∉ (⊥ : Submodule ℂ V)) := proper _ bot_ne_top
  have a := k.2 (L y) (by simpa using hy.2) (L v)
  filter_upwards [p.2 _ hy.1 (L v),a] with t ht htq
  exact ⟨by rw [map_sub,map_smul]; exact ht,by rw [map_sub,map_smul]; simpa using htq⟩

theorem avoid_in {ι : Type} [Finite ι] {P : V → Prop} (p : General P)
    {D : Submodule ℂ V} (h : ∃ z ∈ D, P z) (A : ι → Submodule ℂ V)
    (avoid : ∀ i, ¬ D ≤ A i) : ∃ z ∈ D, P z ∧ ∀ i, z ∉ A i := by
  let H := fun i => (A i).comap D.subtype
  have ne : ∀ i, H i ≠ ⊤ := by
    intro i e
    exact avoid i fun x hx => show (⟨x,hx⟩ : D) ∈ H i from e.symm ▸ Submodule.mem_top
  obtain ⟨u,hu⟩ := Submodule.exists_forall_notMem_of_forall_ne_top H ne
  obtain ⟨v,m,k⟩ := h
  have a : ∀ᶠ t : ℂ in cofinite, ∀ i, u.val - t • v ∉ A i := by
    apply eventually_all.mpr
    intro i
    by_cases l : v ∈ A i
    · exact Eventually.of_forall fun t f =>
        hu i (show u.val ∈ A i by simpa using (A i).add_mem f ((A i).smul_mem t l))
    · exact (proper (A i) (fun e => avoid i (by rw [e]; exact le_top))).2 _ l _
  obtain ⟨t,j,q⟩ := ((p.2 _ k u.val).and a).exists
  exact ⟨_,D.sub_mem u.property (D.smul_mem t m),j,q⟩

end Rank41.Poles

#print axioms Rank41.Poles.selectable
#print axioms Rank41.Poles.initial.some
#print axioms Rank41.Poles.restrict_general
#print axioms Rank41.Poles.avoid_in

