import CubGeneric

/-! # Extra output costs on a full family of supported columns -/

noncomputable section
namespace Rank41.Cub
open Module Matrix Rank41.Incidence
open CoefficientRankSum RectangularCompletion Restriction Pencil
open scoped Classical

variable {ι κ : Type} [Fintype ι] [Fintype κ]
    {F : Square ℂ ι} {G : Square ℂ κ} {D : Submodule ℂ V} {T : Submodule ℂ Mat4}

theorem projection_bound (h : Correct F) (n : Fintype.card ι ≤ 40)
    (d : finrank ℂ D = 2) (s : Finset ι) :
    (11 ≤ s.card → 2 ≤ rk (visible F D s)) ∧
    (15 ≤ s.card → 3 ≤ rk (visible F D s)) ∧
    (21 ≤ s.card → 4 ≤ rk (visible F D s)) := by
  obtain ⟨a,b,l,r,e,f⟩ := original_split h n d s
  have p := isolated_dim F D s
  have q := isolated_dim F.transpose (ann D) sᶜ
  have z := ann_dim D
  rw [d] at p
  rw [show finrank ℂ (ann D) = 2 by omega] at q
  have y := s.card_compl_add_card
  unfold OriginalTable Table at l r
  omega

theorem projection_zero (h : Correct F) (n : Fintype.card ι ≤ 40)
    (d : finrank ℂ D = 3) (s : Finset ι) (m : 20 ≤ s.card) :
    1 ≤ rk (visible F (ann D) s) := by
  obtain ⟨t,j,k⟩ := Finset.exists_subset_card_eq m
  exact (project_hyperplane h n d t k).trans (smaller_mask j F _)

theorem family_cost (c : CorrectOn G T) (d : 2 ≤ finrank ℂ D)
    (f : ∀ x ∈ D, 2 ≤ finrank ℂ (fiber T x)) :
    rk (out G) + 4 * finrank ℂ D ≤ Fintype.card κ + 2 ∧
      ((∀ x ∈ D, 3 ≤ finrank ℂ (fiber T x)) →
        rk (out G) + 4 * finrank ℂ D ≤ Fintype.card κ) := by
  obtain ⟨x,hx,_,p⟩ := regular G D T (by omega)
  obtain ⟨y,r⟩ := p (lt_of_lt_of_le (by decide : 0 < 2) (f x hx))
  have a := r.budget c
  obtain ⟨u,v⟩ := r.tests c d (f _ hx)
  refine ⟨by omega,?_⟩
  intro b
  have w := v (b _ hx)
  omega

theorem family_columns (d : finrank ℂ D = 2) {m : ℕ}
    (f : ∀ x ∈ D, m ≤ finrank ℂ (fiber T x)) : 2 * m ≤ finrank ℂ T := by
  obtain ⟨u,hu,nu⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show D ≠ ⊥ from fun h => by rw [h,finrank_bot] at d; omega)
  obtain ⟨v,hv,nv⟩ := away d.ge nu
  rw [two_mul]
  exact (Nat.add_le_add (f _ hu) (f _ hv)).trans
    ((section_size T nu nv).trans (Submodule.finrank_mono inf_le_left))

theorem family_hyper (d : finrank ℂ D = 3) {m : ℕ}
    (f : ∀ x ∈ D, m ≤ finrank ℂ (fiber T x)) : 3 * m ≤ finrank ℂ T := by
  obtain ⟨E,le,p⟩ := subplane (H := D) (by omega)
  obtain ⟨z,hz,nz⟩ := SetLike.not_le_iff_exists.mp
    (show ¬ D ≤ E from fun b => by have := Submodule.finrank_mono b; omega)
  have ne : z ≠ 0 := fun e => nz (e.symm ▸ E.zero_mem)
  obtain ⟨v,hv,kv⟩ := separate_vec nz
  let U := sectionAt T E
  let L := (rowOuter z).domRestrict (fiber T z)
  have j : Function.Injective L := (injective_iff_map_eq_zero _).mpr fun x h =>
    Subtype.ext ((vecMulVec_eq_zero.mp h).resolve_left ne)
  have dis : U ⊓ LinearMap.range L = ⊥ := by
    apply bot_unique
    rintro _ ⟨⟨_,b⟩,w,rfl⟩
    have e : vecMul v (L w) = 0 := by
      apply dot_tests
      intro u
      rw [dotProduct_comm,← dotProduct_mulVec]
      rw [dotProduct_comm,kv _ (b u)]
    change vecMul v (vecMulVec z w.val) = 0 at e
    rw [vecMul_vecMulVec,dotProduct_comm] at e
    have a : w = 0 := Subtype.ext ((smul_eq_zero.mp e).resolve_left hv)
    rw [a,map_zero]
    exact Submodule.zero_mem _
  have big (x) (hx : x ∈ E) : m ≤ finrank ℂ (fiber U x) :=
    (f _ (le hx)).trans (Submodule.finrank_mono (show fiber T x ≤ fiber U x from
      fun _ a => ⟨a,outer_columns hx _⟩))
  have a := family_columns p big
  have l : U ⊔ LinearMap.range L ≤ T :=
    sup_le inf_le_left (by rintro _ ⟨w,rfl⟩; exact w.property)
  have k := Submodule.finrank_mono l
  have b := Submodule.finrank_sup_add_finrank_inf_eq U (LinearMap.range L)
  rw [dis,finrank_bot,LinearMap.finrank_range_of_inj j] at b
  have t := f _ hz
  omega

theorem plane_seventeen (h : Correct F) (n : Fintype.card ι ≤ 40)
    (j : Inherited F G) (c : CorrectOn G T) (p : finrank ℂ D = 2)
    (l : T ≤ columnsIn D) (f : ∀ x ∈ D, 2 ≤ finrank ℂ (fiber T x)) :
    17 ≤ Fintype.card κ := by
  have four := family_columns p f
  have low := (original_costs h n j c p l).2.1 four
  obtain ⟨s,k,m⟩ := inherited_rank j
  have a := (family_cost c p.ge f).1
  have b := block_bound D _ T l (pool_contains _ _ c)
  rw [p] at a b
  by_contra! bad
  have u := ann_dim (pool G)
  have v := projection_bound (turn_correct h) n (D := ann (pool G)) (by omega) s
  have w := v.2.1 (by omega)
  omega

end Rank41.Cub

#print axioms Rank41.Cub.plane_seventeen
#print axioms Rank41.Cub.family_hyper
