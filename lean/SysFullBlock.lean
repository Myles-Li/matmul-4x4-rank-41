import SysCaps

/-! # Accounting for every active label on a full two-by-three block -/

noncomputable section
namespace Rank41.Restriction
open Module Matrix Rank41.Incidence
open CoefficientRankSum RectangularCompletion Pencil
open scoped Classical

variable {ι κ : Type} [Fintype ι] [Fintype κ]
    {F : Square ℂ ι} {G : Square ℂ κ} {D H : Submodule ℂ V}
    {T : Submodule ℂ Mat4} {x y z w a b : V}


theorem full_plane (c : CorrectOn G T) (d : finrank ℂ D = 2)
    (co : T ≤ columnsIn D) (l : 6 ≤ finrank ℂ T) (u : Fintype.card κ ≤ 21) :
    ∃ H : Submodule ℂ V, finrank ℂ H = 3 ∧
      ∀ x ∈ D, ∀ y ∈ H, vecMulVec x y ∈ T := by
  obtain ⟨a,h,_,v,_⟩ := tangent_cost c d.ge co
  have b := block_bound D _ T co (pool_contains _ _ c)
  have f := output_floor G
  have m := (pool G).finrank_le.trans dimV.le
  rw [d] at h v b
  have p : finrank ℂ (pool G) = 3 := by omega
  let U := columnsIn D ⊓ rowsIn (pool G)
  have q := block_bound D (pool G) U inf_le_left inf_le_right
  rw [p,d] at q
  have eq : T = U := Submodule.eq_of_le_of_finrank_le (le_inf co (pool_contains _ _ c)) (q.trans l)
  exact ⟨_,p,fun _ hx _ hy => eq.ge ⟨outer_columns hx _,outer_rows _ hy⟩⟩

omit [Fintype κ] in
theorem full_essential (G : Square ℂ κ) [Finite κ]
    (d : finrank ℂ D = 2) (e : finrank ℂ H = 3)
    (l : ∀ x ∈ D, ∀ y ∈ H, vecMulVec x y ∈ T)
    (live : ∀ i, ∃ x ∈ D, ∃ y ∈ H, G.right i (vecMulVec x y) ≠ 0) :
    ∃ x y, Point G D T x y ∧ 3 ≤ finrank ℂ (fiber T x) ∧
      ∀ i, G.right i (vecMulVec x y) ≠ 0 := by
  choose a ha b hb m using live
  let L (i : κ) := LinearMap.ker ((evalCol (G.right i) (b i)).domRestrict D)
  obtain ⟨x,nx,g⟩ := general_vector (show 0 < finrank ℂ D by omega) L
  let R (i : κ) := LinearMap.ker (((G.right i).comp (rowOuter x.val)).domRestrict H)
  obtain ⟨y,ny,q⟩ := general_vector (show 0 < finrank ℂ H by omega) R
  have r (i) : G.right i (vecMulVec x.val y.val) ≠ 0 := by
    intro z
    have t : (⟨b i,hb i⟩ : H) ∈ R i := (q i z).symm ▸ Submodule.mem_top
    exact m i (show (⟨a i,ha i⟩ : D) ∈ L i from (g i t).symm ▸ Submodule.mem_top)
  have f : H ≤ fiber T x.val := fun _ hy => l _ x.property _ hy
  refine ⟨x.val,y.val,?_,e.ge.trans (Submodule.finrank_mono f),r⟩
  refine ⟨x.property,fun s => nx (Subtype.ext s),f y.property,fun s => ny (Subtype.ext s),
    fun _ _ i z => (r i z).elim,?_⟩
  intro z hz
  exact ⟨0,by rw [vecMulVec_zero,sub_zero]; exact l _ hz _ y.property,fun i q => (r i q).elim⟩

theorem word_budget (p : Point G D T x y) (c : CorrectOn G T) :
    rk (out G) + rk (Xword G x y) + rk (obstacle G x y) ≤ Fintype.card κ + 4 := by
  let L := Xword G x y
  let U := (out G).comp L
  have b : rk U ≤ 4 := by
    have sub : LinearMap.range U ≤ LinearMap.range (colOuter y) := by
      rintro _ ⟨M,rfl⟩
      exact ⟨M *ᵥ x,(mul_vecMulVec M x y).symm.trans (c _ p.row _).symm⟩
    exact (Submodule.finrank_mono sub).trans ((colOuter y).finrank_range_le.trans dimV.le)
  let W := L.domRestrict (LinearMap.ker U)
  have sub : LinearMap.range W ≤ (LinearMap.ker (obstacle G x y)).map (LinearMap.ker (out G)).subtype := by
    rintro _ ⟨M,rfl⟩
    exact ⟨⟨W M,M.property⟩,(Submodule.Quotient.mk_eq_zero _).mpr ⟨M.val,rfl⟩,rfl⟩
  have f := Submodule.finrank_mono sub
  rw [Submodule.finrank_map_subtype_eq] at f
  have k := rk_restrict U L
  have s := (obstacle G x y).finrank_range_add_finrank_ker
  have q := (out G).finrank_range_add_finrank_ker
  rw [finrank_pi] at q
  unfold rk at *
  unfold W at f
  unfold L at k f
  omega

variable [DecidableEq ι] {s : Finset ι}

theorem large_output (h : Correct F) (n : Fintype.card ι ≤ 40)
    (d : finrank ℂ D = 2) (e : finrank ℂ H = 3) (m : 25 ≤ s.card)
    (c : CorrectOn (retain F s) T)
    (l : ∀ x ∈ D, ∀ y ∈ H, vecMulVec x y ∈ T) :
    14 ≤ rk (out (retain F s)) := by
  let G := retain F s
  have a : H ≤ pool G := by
    obtain ⟨x,hx,nx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (show D ≠ ⊥ from fun t => by rw [t,finrank_bot] at d; omega)
    obtain ⟨z,hz⟩ := normalized_dot nx
    intro y hy
    have t := pool_contains G T c (l _ hx _ hy) z
    rwa [vecMul_vecMulVec,dotProduct_comm,hz,one_smul] at t
  have q := e.ge.trans (Submodule.finrank_mono a)
  have f := output_floor G
  have j : Inherited F G := ⟨⟨fun i => i.val,fun _ _ p => Subtype.ext p⟩,fun _ => rfl⟩
  obtain ⟨u,b,k⟩ := inherited_rank j
  rw [Fintype.card_coe] at b
  change 14 ≤ rk (out G)
  by_contra! low
  have p : finrank ℂ (pool G) = 3 := by omega
  have y := hyperplane_projection (turn_correct h) n p u (by omega)
  omega

end Rank41.Restriction

#print axioms Rank41.Restriction.full_essential
#print axioms Rank41.Restriction.word_budget
#print axioms Rank41.Restriction.large_output
