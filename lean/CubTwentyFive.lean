import CubThreeKernel

/-! # A family of three rows on a hyperplane needs twenty-five original outputs -/

noncomputable section
namespace Rank41.Cub
open Module Matrix Rank41.Incidence
open CoefficientRankSum RectangularCompletion Restriction Pencil
open scoped Classical

variable {ι κ : Type} [Fintype ι] [Fintype κ] {F : Square ℂ ι}
    {G : Square ℂ κ} {T : Submodule ℂ Mat4} {D : Submodule ℂ V}

theorem twenty_five (h : Correct F) (n : Fintype.card ι ≤ 40)
    (j : Inherited F G) (c : CorrectOn G T) (l : T ≤ columnsIn D)
    (d : finrank ℂ D = 3) (t : ∀ x ∈ D, 3 ≤ finrank ℂ (fiber T x)) :
    25 ≤ Fintype.card κ ∧
      (Fintype.card κ ≤ 25 → finrank ℂ (pool G) = 3 ∧ rk (out G) ≤ 13) := by
  obtain ⟨s,m,g⟩ := inherited_rank j
  have w := (family_cost c (by rw [d]; decide : 2 ≤ finrank ℂ D)
    (fun x hx => (by decide : 2 ≤ 3).trans (t x hx))).2 t
  have p := block_bound _ _ _ l (pool_contains _ _ c)
  have f := family_hyper d t
  rw [d] at w p
  have z (u : Fintype.card κ ≤ 25) : finrank ℂ (pool G) = 3 := by omega
  refine ⟨?_,fun a => ⟨z a,by omega⟩⟩
  by_contra! bad
  have k := z (by omega)
  have j0 := projection_zero (turn_correct h) n k s (by omega)
  omega

variable [DecidableEq ι] {v : V} {s : Finset ι}

theorem fourteen_cap (h : Correct F) (n : Fintype.card ι ≤ 40)
    (s : Finset ι) (d : finrank ℂ D = 3)
    (t : ∀ x ∈ D, 3 ≤ finrank ℂ (fiber (freeInputs F s) x)) : s.card ≤ 14 := by
  obtain ⟨a,b,L,R,c,f,j,_,x,y⟩ := two_crops h D s
  have d' := ann_dim D
  have p : finrank ℂ (ann D) = 1 := by omega
  have k := on_line f p (iso_le _ _ _)
  have l := (twenty_five h n j c (iso_le _ _ _) d
    (fun x hx => (t _ hx).trans (Submodule.finrank_mono (restricted_fiber s F x hx)))).1
  have e := isolated_dim F.transpose (ann D) sᶜ
  have g := s.card_compl_add_card
  rw [p] at e
  rw [Fintype.card_fin] at k l
  omega

theorem crop_retained (h : Correct F) (D : Submodule ℂ V) (s : Finset ι) :
    ∃ (r : ℕ) (G : Square ℂ (Fin r)), r + rk (visible F.transpose (ann D) sᶜ) = sᶜ.card ∧
      CorrectOn G (isolated F D s) ∧ Inherited (retain F sᶜ) G := by
  let W := visible F.transpose (ann D) sᶜ
  obtain ⟨a,ha⟩ := W.rangeRestrict.exists_rightInverse_of_surjective W.range_rangeRestrict
  let u := trMat.comp ((columnsIn (ann D)).subtype.comp a)
  have kill (v) (B) (hb : B ∈ isolated F D s) : u v * B = 0 :=
    inner_zero (a v).property ((isolated_iff _ _ _ _).mp hb).1
  have sep (v) (z : ∀ i, (retain F sᶜ).left i (u v) = 0) : v = 0 := by
    have v' : W.rangeRestrict (a v) = v := LinearMap.congr_fun ha v
    rw [← v']
    exact Subtype.ext (funext z)
  have c : CorrectOn (retain F sᶜ) (isolated F D s) := by
    intro B b M
    exact retain_eval F h sᶜ _ _ fun i hi =>
      Or.inr (((isolated_iff _ _ _ _).mp b).2 i (Finset.notMem_compl.mp hi))
  obtain ⟨r,G,e,cor,j⟩ := cancel c u kill sep
  rw [Fintype.card_coe] at e
  exact ⟨r,G,e,cor,j⟩

omit [Fintype ι] [DecidableEq ι] in
theorem original_retained (s : Finset ι) (j : Inherited (retain F s) G) :
    Inherited F G ∧ ∃ t ⊆ s, t.card = Fintype.card κ ∧
      rk (visible (turn F) (ann (pool G)) t) + 4 * finrank ℂ (pool G) ≤ rk (out G) := by
  obtain ⟨p,h⟩ := j
  let m : κ ↪ ι := ⟨fun i => (p i).val,fun _ _ e => p.injective (Subtype.ext e)⟩
  let t := Finset.univ.map m
  let U := LinearMap.range (out G)
  let L := (projectOut (ann (pool G))).domRestrict U
  refine ⟨⟨m,h⟩,t,?_,by simp [t],?_⟩
  · intro i hi
    obtain ⟨x,_,rfl⟩ := Finset.mem_map.mp hi
    exact (p x).property
  apply le_trans _ (project_rank G)
  apply Nat.add_le_add_right
  apply read_dimension (LinearMap.range L)
  rintro ⟨i,hi⟩
  obtain ⟨k,_,rfl⟩ := Finset.mem_map.mp hi
  have v : F.output (m k) ∈ U := by
    rw [← show G.output k = F.output (m k) from h k]
    exact ⟨Pi.single k 1,by simp [out,Pi.single_apply]⟩
  exact ⟨⟨_,v⟩,rfl⟩

end Rank41.Cub

#print axioms Rank41.Cub.fourteen_cap
#print axioms Rank41.Cub.original_retained
