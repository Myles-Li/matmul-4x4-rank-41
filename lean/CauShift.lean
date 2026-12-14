import VaryRank

/-! # A small invariant extension from a pencil of diagonal shifts

Take the span of all preimages of the target under the pencil. The span
contains every relevant kernel, so the rank bound persists at infinity.
-/

noncomputable section
namespace Rank41.Cauchy
open Module Filter

variable {Y : Type} [AddCommGroup Y] [Module ℂ Y] [FiniteDimensional ℂ Y]

/-- No nonzero vector of the indicated subspace is an eigenvector. -/
def Free (D : End ℂ Y) (V : Submodule ℂ Y) : Prop :=
  ∀ h : ℂ, ∀ v ∈ V, D v = h • v → v = 0

variable {D : End ℂ Y} {U V W Z : Submodule ℂ Y}

omit [FiniteDimensional ℂ Y] in
theorem Free.mono (p : Free D V) (l : W ≤ V) : Free D W :=
  fun h v hv => p h v (l hv)

omit [FiniteDimensional ℂ Y] in
theorem Free.shift (p : Free D V) (a : ℂ) : Free (D - a • LinearMap.id) V := by
  intro h v hv e
  apply p (h+a) v hv
  rw [add_smul,← sub_eq_iff_eq_add]
  exact e

omit [FiniteDimensional ℂ Y] in
theorem Free.inj (p : Free D V) : Function.Injective (D.domRestrict V) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  exact Subtype.ext (p 0 _ x.property (by rw [zero_smul]; exact hx))

theorem Free.preimage (p : Free D V) (U : Submodule ℂ Y) :
    finrank ℂ ↥(U ⊔ V.map D) + finrank ℂ ↥(V ⊓ U.comap D) =
      finrank ℂ U + finrank ℂ V := by
  have a : finrank ℂ (V.map D) = finrank ℂ V := by
    rw [← LinearMap.range_domRestrict,LinearMap.finrank_range_of_inj p.inj]
  have m : (V ⊓ U.comap D).map D = U ⊓ V.map D := by
    apply le_antisymm
    · rintro _ ⟨y,hy,rfl⟩
      exact ⟨hy.2,y,hy.1,rfl⟩
    rintro x ⟨h,⟨y,g,rfl⟩⟩
    exact ⟨y,⟨g,h⟩,rfl⟩
  have b : finrank ℂ ↥(U ⊓ V.map D) = finrank ℂ ↥(V ⊓ U.comap D) := by
    rw [← m,← LinearMap.range_domRestrict,LinearMap.finrank_range_of_inj (p.mono inf_le_left).inj]
  simpa only [a,b] using Submodule.finrank_sup_add_finrank_inf_eq U (V.map D)

theorem preimage_rank (D : End ℂ Y) (U V : Submodule ℂ Y) :
    rk (U.mkQ.comp (D.domRestrict V)) + finrank ℂ ↥(V ⊓ U.comap D) =
      finrank ℂ V := by
  let L := U.mkQ.comp (D.domRestrict V)
  have e : (LinearMap.ker L).map V.subtype = V ⊓ U.comap D := by
    apply le_antisymm
    · rintro _ ⟨x,hx,rfl⟩
      exact ⟨x.property,(Submodule.Quotient.mk_eq_zero U).mp hx⟩
    intro v h
    exact ⟨⟨v,h.1⟩,(Submodule.Quotient.mk_eq_zero U).mpr h.2,rfl⟩
  rw [← e,Submodule.finrank_map_subtype_eq]
  exact L.finrank_range_add_finrank_ker

/-- A small image after general shifts yields a single small extension. -/
theorem extension (p : Free D V)
    (s : ∀ᶠ h : ℂ in cofinite,
      finrank ℂ ↥(U ⊔ V.map (D - h • LinearMap.id)) ≤ finrank ℂ V + 1) :
    ∃ W : Submodule ℂ Y, W ≤ V ∧ W.map D ≤ U ⊔ W ∧
      finrank ℂ ↥(U ⊔ W) ≤ finrank ℂ W + 1 := by
  let K := fun h : ℂ => V ⊓ U.comap (D - h • LinearMap.id)
  let W := ⨆ h, K h
  have incl (h : ℂ) : K h ≤ W := le_iSup K h
  have sub : W ≤ V := iSup_le fun _ => inf_le_left
  refine ⟨W,sub,Submodule.map_le_iff_le_comap.mpr ?_,?_⟩
  · apply iSup_le
    intro h v hv
    change D v ∈ U ⊔ W
    have a : D v - h • v ∈ U := hv.2
    exact Submodule.mem_sup.mpr ⟨_,a,_,W.smul_mem h (incl h hv),sub_add_cancel _ _⟩
  let A := U.mkQ.comp W.subtype
  let B := U.mkQ.comp (D.domRestrict W)
  obtain ⟨h,lo,hi⟩ := ((Motion.keep_rank A B).and s).exists
  have big : finrank ℂ U ≤ finrank ℂ (K h) + 1 := by
    have x := (p.shift h).preimage U
    unfold K
    omega
  have e : B - h • A = U.mkQ.comp ((D - h • LinearMap.id).domRestrict W) := by
    apply LinearMap.ext
    intro w
    change U.mkQ (D w.val) - h • U.mkQ w.val = U.mkQ (D w.val - h • w.val)
    rw [map_sub,map_smul]
  rw [e] at lo
  have g : K h ≤ W ⊓ U.comap (D - h • LinearMap.id) :=
    le_inf (incl h) inf_le_right
  have m := Submodule.finrank_mono g
  have l := preimage_rank (D - h • LinearMap.id) U W
  have r := preimage_rank (LinearMap.id : End ℂ Y) U W
  rw [Submodule.comap_id,inf_comm] at r
  change rk A + finrank ℂ ↥(U ⊓ W) = _ at r
  have t := Submodule.finrank_sup_add_finrank_inf_eq U W
  omega

end Rank41.Cauchy

#print axioms Rank41.Cauchy.extension
