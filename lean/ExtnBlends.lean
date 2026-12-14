import ExtnQuad

/-! # Size of mixed products on a panel -/

noncomputable section
namespace Rank41.Extn
open Module Matrix Rank41.Incidence Radial Motion Pencil Filter
variable {n : ℕ} (r : Radial n)

def blends (S : Submodule ℂ T) : Submodule ℂ Quad :=
  Submodule.span ℂ {Q | ∃ x ∈ S, ∃ y, blend x y = Q}

variable {S D : Submodule ℂ T} {x : T}

theorem blend_mem (h : x ∈ S) (y : T) : blend x y ∈ blends S :=
  Submodule.subset_span ⟨x,h,y,rfl⟩

theorem blends_mono (h : D ≤ S) : blends D ≤ blends S := by
  apply Submodule.span_le.mpr
  rintro _ ⟨x,hx,y,rfl⟩
  exact blend_mem (h hx) y

theorem blends_sym (S : Submodule ℂ T) : blends S ≤ symmetric := by
  apply Submodule.span_le.mpr
  rintro _ ⟨x,hx,y,rfl⟩
  exact sym_blend x y

theorem blends_eval (l : Form) (h : S ≤ LinearMap.ker l) {Q : Quad} (m : Q ∈ blends S) :
    Q l ∈ S := by
  suffices blends S ≤ S.comap (LinearMap.applyₗ l) from this m
  apply Submodule.span_le.mpr
  rintro _ ⟨x,hx,y,rfl⟩
  change blend x y l ∈ S
  rw [blend_apply,show l x = 0 from h hx,zero_smul,zero_add]
  exact S.smul_mem _ hx

theorem blends_ker (h : x ∉ S) {y : T} (m : blend x y ∈ blends S) : y ∈ S := by
  obtain ⟨l,nl,hl⟩ := Submodule.exists_le_ker_of_notMem h
  have e := blends_eval l hl m
  have q : l (blend x y l) = 0 := hl e
  rw [blend_apply,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,
    mul_comm (l y),← two_mul] at q
  have a := (mul_eq_zero.mp ((mul_eq_zero.mp q).resolve_left two_ne_zero)).resolve_left nl
  rw [blend_apply,a,zero_smul,add_zero] at e
  exact (S.smul_mem_iff nl).mp e

theorem dim_product_t (X : Type) [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X] :
    finrank ℂ (T × X) = 6 + finrank ℂ X := by rw [finrank_prod,dimT]

theorem blends_grow (d : D ≤ S) (m : x ∈ S) (h : x ∉ D) :
    finrank ℂ (blends D) + 6 ≤ finrank ℂ (blends S) + finrank ℂ D := by
  let L := (blend x).coprod (blends D).subtype
  let K := LinearMap.ker L
  let R := (LinearMap.fst ℂ T (blends D)).domRestrict K
  have eq (u : K) : blend x u.val.1 = -u.val.2.val :=
    eq_neg_of_add_eq_zero_left u.property
  have inj : Function.Injective R := by
    intro u v h
    apply Subtype.ext
    refine Prod.ext h (Subtype.ext (neg_injective ?_))
    rw [← eq,← eq,show u.val.1 = v.val.1 from h]
  have sub : LinearMap.range R ≤ D := by
    rintro _ ⟨u,rfl⟩
    exact blends_ker h (show blend x u.val.1 ∈ blends D by
      rw [eq]; exact (blends D).neg_mem u.val.2.property)
  have t := Submodule.finrank_mono sub
  rw [LinearMap.finrank_range_of_inj inj] at t
  have up : LinearMap.range L ≤ blends S := by
    rintro _ ⟨⟨u,v⟩,rfl⟩
    exact (blends S).add_mem (blend_mem m u) (blends_mono d v.property)
  have a := Submodule.finrank_mono up
  have z := LinearMap.finrank_range_add_finrank_ker (K := ℂ) (V := T × ↥(blends D)) (V₂ := Quad) L
  rw [dim_product_t] at z
  unfold K at t
  omega

theorem blends_size (S : Submodule ℂ T) :
    13 * finrank ℂ S ≤ 2 * finrank ℂ (blends S) + finrank ℂ S * finrank ℂ S := by
  have step (k : ℕ) (hk : k ≤ finrank ℂ S) : ∃ D ≤ S, finrank ℂ D = k ∧
      13 * k ≤ 2 * finrank ℂ (blends D) + k * k := by
    induction k with
    | zero => exact ⟨⊥,bot_le,finrank_bot _ _,by omega⟩
    | succ k ih =>
      obtain ⟨D,d,dimD,t⟩ := ih (by omega)
      obtain ⟨x,hx,nx⟩ := SetLike.exists_of_lt (lt_of_le_of_ne d (by
        intro e; rw [e] at dimD; omega))
      let E := D ⊔ line x
      have lt : D < E := lt_of_le_of_ne le_sup_left (fun e =>
        nx ((sup_eq_left.mp e.symm) (Submodule.mem_span_singleton_self _)))
      have high : finrank ℂ E ≤ k+1 := ((D.finrank_add_le_finrank_add_finrank (line x)).trans
        (Nat.add_le_add dimD.le (line_le x)))
      have low := Submodule.finrank_lt_finrank_of_lt lt
      have g := blends_grow lt.le (Submodule.mem_sup_right
        (Submodule.mem_span_singleton_self _)) nx
      refine ⟨E,sup_le d ((Submodule.span_singleton_le_iff_mem _ _).mpr hx),by omega,?_⟩
      change finrank ℂ (blends D) + 6 ≤ finrank ℂ (blends E) + _ at g
      simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
      omega
  obtain ⟨D,h,t,sz⟩ := step _ le_rfl
  rwa [Submodule.eq_of_le_of_finrank_le h t.ge] at sz

end Rank41.Extn

#print axioms Rank41.Extn.blends_size
