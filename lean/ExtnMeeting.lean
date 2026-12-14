import ExtnMinor

/-! # Intersections of two six-dimensional shot spaces -/

noncomputable section
namespace Rank41.Extn
open Module Matrix Rank41.Incidence Radial Motion Pencil Filter
variable {n : ℕ} (r : Radial n)

abbrev localRelations (a : Fin n → Form) (u : Words n) := onSet a {i | u i ≠ 0}

structure Match (a : Fin n → Form) (u v : Words n) where
  P : Pair
  L : Pair
  free : LinearPencil.Free P L
  eq : ∀ x, diagonal a u (P x) = diagonal a v (L x)

variable {a : Fin n → Form} {u v : Words n}

theorem meeting (f : LinearPencil.Free (diagonal a u) (diagonal a v))
    (d : finrank ℂ (localRelations a u) ≤ 2)
    {S : Submodule ℂ (Words n)} (sub : LinearMap.range (diagonal a u) ⊔
      LinearMap.range (diagonal a v) ≤ S) (size : finrank ℂ S ≤ 10) :
    S ≤ LinearMap.range (diagonal a u) ⊔ LinearMap.range (diagonal a v) ∧
      Nonempty (Match a u v) := by
  let F := diagonal a u
  let G := diagonal a v
  let L := F.coprod (-G)
  let K := LinearMap.ker L
  let A := (LinearMap.fst ℂ T T).domRestrict K
  let B := (LinearMap.snd ℂ T T).domRestrict K
  have eq (x : K) : F (A x) = G (B x) :=
    sub_eq_zero.mp (by rw [sub_eq_add_neg]; exact x.property)
  have ip : Function.Injective A := fun x y h =>
    Subtype.ext (Prod.ext h (f.right ((eq x).symm.trans ((congrArg F h).trans (eq y)))))
  have iq : Function.Injective B := fun x y h =>
    Subtype.ext (Prod.ext (f.left ((eq x).trans ((congrArg G h).trans (eq y).symm))) h)
  have sep (x : K) (t : ℂ) (h : B x = t • A x) : x = 0 := by
    by_cases nt : t = 0
    · apply iq
      rw [h,nt,zero_smul,map_zero]
    have v := eq x
    rw [h,map_smul] at v
    apply ip
    rw [map_zero]
    exact f.apart t⁻¹ _ (show G (A x) = t⁻¹ • F (A x) by rw [v,inv_smul_smul₀ nt])
  have low : LinearMap.range L ≤ LinearMap.range F ⊔ LinearMap.range G := by
    rintro _ ⟨⟨x,y⟩,rfl⟩
    exact Submodule.add_mem_sup ⟨x,rfl⟩ ⟨-y,map_neg G y⟩
  have t := L.finrank_range_add_finrank_ker
  rw [finrank_prod,dimT] at t
  change _ + finrank ℂ K = _ at t
  have t' := (Submodule.finrank_mono (low.trans sub)).trans size
  have kd : finrank ℂ K = 2 := by
    by_contra n
    have k : 3 ≤ finrank ℂ K := by omega
    have upper := (Submodule.finrank_map_le toWave (localRelations a u)).trans d
    refine Nat.not_le_of_lt (Nat.lt_succ_of_le upper)
      (three_brackets A B k ip (fun x n c h => n (sep _ c h)) _ ?_)
    intro x y
    refine ⟨minor (A x) (A y) (B x) (B y),⟨sym_minor _ _ _ _,?_⟩,quadWave_minor _ _ _ _⟩
    exact fun _ hi => matched_minor (eq x) (eq y) (.inl hi)
  have e : LinearMap.range L = S := Submodule.eq_of_le_of_finrank_le (low.trans sub) (by omega)
  let j := LinearEquiv.ofFinrankEq (R := ℂ) Two K (dim_two.trans kd.symm)
  refine ⟨e.ge.trans low,⟨⟨A.comp j.toLinearMap,B.comp j.toLinearMap,
    ⟨ip.comp j.injective,iq.comp j.injective,?_⟩,fun x => eq (j x)⟩⟩⟩
  intro c x h
  exact j.injective ((sep (j x) c h).trans (map_zero j).symm)

theorem Match.mem (m : Match a u v) {D : Submodule ℂ (Words n)}
    (h : D ≤ LinearMap.range (diagonal a u) ⊔ LinearMap.range (diagonal a v)) :
    determinant m.P m.L ∈ onSet a (visible D) := by
  refine ⟨sym_minor _ _ _ _,?_⟩
  rintro i ⟨w,hw,nw⟩
  apply matched_minor (m.eq e₁) (m.eq e₂)
  by_contra! z
  obtain ⟨_,⟨x,rfl⟩,_,⟨y,rfl⟩,rfl⟩ := Submodule.mem_sup.mp (h hw)
  exact nw (by rw [Pi.add_apply,diagonal_apply,diagonal_apply,z.1,z.2,zero_mul,zero_mul,add_zero])

end Rank41.Extn

#print axioms Rank41.Extn.meeting
