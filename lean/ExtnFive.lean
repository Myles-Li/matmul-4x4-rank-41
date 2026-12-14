import ExtnWedge

/-! # A common five-dimensional target for the contracted relations -/

noncomputable section
namespace Rank41.Extn
open Module Matrix Rank41.Incidence Radial Motion Pencil Filter
variable {n : ℕ} (r : Radial n)

variable {Z : Type} [AddCommGroup Z] [Module ℂ Z] [FiniteDimensional ℂ Z]

theorem symm_range {M : Wave} (h : Symmetric M) {w : V}
    (e : ∀ a, (M a).1 = 0 → w ⬝ᵥ a = 0) :
    w ∈ LinearMap.range (head.comp M) := by
  by_contra n
  obtain ⟨v,nv,hv⟩ := separate_vec n
  apply nv
  apply e
  apply dot_tests
  intro a
  rw [dotProduct_comm,h]
  exact hv _ ⟨a,rfl⟩

theorem symm_included {M N : Wave} {D : Submodule ℂ T}
    (ih : ∀ x ∈ D, x.1 = 0 → x = 0)
    (m : Symmetric M) (n : Symmetric N)
    (i : LinearMap.range M ≤ D) (j : LinearMap.range N ≤ D)
    (k : ∀ a, N a = 0 → M a = 0) : LinearMap.range M ≤ LinearMap.range N := by
  rintro _ ⟨u,rfl⟩
  have sub : (M u).1 ∈ LinearMap.range (head.comp N) := by
    apply symm_range n
    intro v hv
    rw [m,k v (ih _ (j ⟨_,rfl⟩) hv)]
    exact zero_dotProduct _
  obtain ⟨v,hv⟩ := sub
  exact ⟨v,sub_eq_zero.mp (ih _ (D.sub_mem (j ⟨v,rfl⟩) (i ⟨u,rfl⟩))
    (sub_eq_zero.mpr hv))⟩

theorem symm_match {f g : T →ₗ[ℂ] Z} (p : LinearPencil.Free f g)
    {M N : Wave} {D : Submodule ℂ T}
    (ih : ∀ x ∈ D, x.1 = 0 → x = 0)
    (m : Symmetric M) (n : Symmetric N)
    (i : LinearMap.range M ≤ D) (j : LinearMap.range N ≤ D)
    (k : ∀ a, f (M a) = g (N a)) : M = 0 := by
  by_contra bad
  have pos : 0 < finrank ℂ (LinearMap.range M) := Nat.pos_of_ne_zero (fun eq =>
    bad (LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp eq)))
  have l : LinearMap.range M ≤ LinearMap.range N := symm_included ih m n i j
    (fun a ha => p.left (by rw [k,ha,map_zero,map_zero]))
  have d := LinearPencil.growth p (W := LinearMap.range (f.domRestrict (LinearMap.range M)))
    pos (fun a ha => ⟨⟨a,ha⟩,rfl⟩) (by
      intro a ha
      obtain ⟨v,rfl⟩ := l ha
      exact ⟨⟨_,show M v ∈ LinearMap.range M from ⟨v,rfl⟩⟩,k v⟩)
  exact (Nat.not_lt_of_le (LinearMap.finrank_range_le _)) d

theorem five_space {f g : T →ₗ[ℂ] Z} (p : LinearPencil.Free f g)
    (S : Submodule ℂ Wave) (d : 3 ≤ finrank ℂ S) (sym : ∀ M ∈ S, Symmetric M)
    (D : Submodule ℂ T) (size : finrank ℂ D ≤ 4)
    (supp : ∀ M ∈ S, LinearMap.range M ≤ D)
    (u v : Wave →ₗ[ℂ] V)
    (a : ∀ M ∈ S, u M ∈ LinearMap.range (head.comp M))
    (b : ∀ M ∈ S, v M ∈ LinearMap.range (head.comp M))
    (link : ∀ M ∈ S, ∀ N ∈ S, u M = v N → ∀ t, f (M t) = g (N t)) : False := by
  let : AddCommGroup S := Module.addCommMonoidToAddCommGroup ℂ
  let F : S →ₗ[ℂ] V := u.domRestrict S
  let G : S →ₗ[ℂ] V := v.domRestrict S
  have fi : Function.Injective F := by
    apply (injective_iff_map_eq_zero F).mpr
    intro M h
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    apply p.left
    have t := link _ M.property _ S.zero_mem (show u M.val = v 0 from
      h.trans (map_zero v).symm) x
    rw [LinearMap.zero_apply,map_zero] at t
    exact t.trans (map_zero f).symm
  have gi : Function.Injective G := by
    apply (injective_iff_map_eq_zero G).mpr
    intro M h
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    apply p.right
    have t := link _ S.zero_mem _ M.property (show u 0 = v M.val from
      (map_zero u).trans h.symm) x
    rw [LinearMap.zero_apply,map_zero] at t
    exact t.symm.trans (map_zero g).symm
  have fg : LinearPencil.Free F G := by
    refine ⟨fi,gi,?_⟩
    intro c M eq
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    apply p.apart c
    have t := link _ (S.smul_mem c M.property) _ M.property
      (show u (c • M.val) = v M.val from (map_smul u c _).trans eq.symm) x
    rw [LinearMap.smul_apply,map_smul] at t
    exact t.symm
  have md (M : S) (w : V) (h : w ∈ LinearMap.range (head.comp M.val)) :
      w ∈ LinearMap.range (head.domRestrict D) := by
    obtain ⟨t,rfl⟩ := h
    exact ⟨⟨_,supp M M.property ⟨t,rfl⟩⟩,rfl⟩
  have r := LinearPencil.growth fg (U := ⊤)
    (show 0 < finrank ℂ (⊤ : Submodule ℂ S) by rw [finrank_top]; omega)
    (fun M _ => md M _ (a _ M.property)) (fun M _ => md M _ (b _ M.property))
  rw [finrank_top] at r
  have k := (head.domRestrict D).finrank_range_add_finrank_ker
  have ih (x : T) (h : x ∈ D) (e : x.1 = 0) : x = 0 := by
    have m : (⟨x,h⟩ : D) ∈ LinearMap.ker (head.domRestrict D) := e
    rw [Submodule.finrank_eq_zero.mp (show finrank ℂ (LinearMap.ker
      (head.domRestrict D)) = 0 by omega),Submodule.mem_bot] at m
    exact congrArg (fun x : D => x.val) m
  let A := F.coprod (-G)
  have ne : LinearMap.ker A ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by
    rw [finrank_prod,dimV]
    omega)
  obtain ⟨⟨M,N⟩,eq,nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
  have e : u M.val = v N.val := sub_eq_zero.mp (by rw [sub_eq_add_neg]; exact eq)
  have z := symm_match p ih (sym _ M.property) (sym _ N.property) (supp _ M.property)
    (supp _ N.property) (link _ M.property _ N.property e)
  exact nz (Prod.ext (Subtype.ext z)
    (gi (show v N.val = G 0 by rw [← e,z,map_zero,map_zero])))

end Rank41.Extn

#print axioms Rank41.Extn.five_space
