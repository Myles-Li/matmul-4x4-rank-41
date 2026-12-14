import SevenRank

/-! # The kernel of the cubic evaluation has dimension at most one -/

noncomputable section
namespace Rank41.Seven
open Module Matrix Rank41.Incidence Rank41.Radial
open Pencil Restriction Twv


theorem one_family {X Y Z : Type} [AddCommMonoid X] [Module ℂ X] [Module.Finite ℂ X]
    [AddCommMonoid Y] [Module ℂ Y] [Module.Finite ℂ Y]
    [AddCommMonoid Z] [Module ℂ Z] [Module.Finite ℂ Z]
    (L : X →ₗ[ℂ] Y →ₗ[ℂ] Z) (pos : 0 < finrank ℂ Y) (d : finrank ℂ Z ≤ finrank ℂ Y)
    (inj : ∀ u v, v ≠ 0 → L u v = 0 → u = 0) : finrank ℂ X ≤ 1 := by
  let : AddCommGroup X := Module.addCommMonoidToAddCommGroup ℂ
  let : AddCommGroup Y := Module.addCommMonoidToAddCommGroup ℂ
  let : AddCommGroup Z := Module.addCommMonoidToAddCommGroup ℂ
  by_cases h : 0 < finrank ℂ X
  case neg => omega
  let : Nontrivial X := finrank_pos_iff.mp h
  obtain ⟨x,n⟩ := exists_ne (0 : X)
  have p : (⊤ : Submodule ℂ X) ≤ Submodule.span ℂ {x} := by
    intro y _
    rcases singular_member (L x) (L y) pos d with ⟨v,m,t⟩ | ⟨c,v,m,t⟩
    · exact (n (inj _ _ m t)).elim
    have k : y - c • x = 0 := inj _ v m (by
      rw [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,t,sub_self])
    exact Submodule.mem_span_singleton.mpr ⟨c,(sub_eq_zero.mp k).symm⟩
  have u := (Submodule.finrank_mono p).trans (finrank_span_singleton n).le
  rwa [finrank_top] at u
variable {C : Submodule ℂ (End ℂ V)} {y : V}

theorem center_surjective (g : Net C y) {f : V →ₗ[ℂ] End ℂ V}
    (h : f ∈ center C y) (n : f ≠ 0) :
    LinearMap.range f = localSpace C y :=
  Submodule.eq_of_le_of_finrank_le (supported h)
    (g.local_dim.le.trans (pencil_rank g h n))

theorem center_dim (g : Net C y) : finrank ℂ (center C y) ≤ 1 := by
  obtain ⟨H,h⟩ := Submodule.exists_isCompl (ray y)
  have eq : finrank ℂ H = 3 := by
    have j := Submodule.finrank_add_eq_of_isCompl h
    rw [dimV,show finrank ℂ (ray y) = 1 from finrank_span_singleton g.ny] at j
    exact Nat.add_left_cancel j
  let L : center C y →ₗ[ℂ] H →ₗ[ℂ] localSpace C y :=
    { toFun := fun u => (u.val.domRestrict H).codRestrict _
        (fun v => supported u.property ⟨v.val,rfl⟩)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  apply one_family L (by rw [eq]; decide) (by rw [eq,g.local_dim])
  intro u z nz v
  by_contra a
  have d := u.val.finrank_range_add_finrank_ker
  rw [center_surjective g u.property (fun e => a (Subtype.ext e)),g.local_dim,dimV] at d
  have p : ray y = LinearMap.ker u.val :=
    Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr u.property.2)
      (by rw [show finrank ℂ (ray y) = 1 from finrank_span_singleton g.ny];omega)
  exact nz (Subtype.ext (Submodule.disjoint_def.mp h.disjoint z.val
    (p.ge (show u.val z.val = 0 from congrArg Subtype.val v)) z.property))

end Rank41.Seven

#print axioms Rank41.Seven.center_dim
