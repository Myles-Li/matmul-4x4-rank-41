import TwvTests

/-! # The four selected row variables -/

noncomputable section
namespace Rank41.Twv
open Module Matrix Rank41.Incidence Rank41.Radial



theorem hits_full {R : Submodule ℂ PlaneRows} (d : 6 ≤ finrank ℂ R) :
    ∃ x y : V, Function.Surjective (((hit x).prod (hit y)).domRestrict R) := by
  obtain ⟨x,nx,f⟩ := one_hit
    (H := ⊤) (R := R) (fun _ _ => ⟨trivial,trivial⟩) (by rw [finrank_top,dimV]; omega)
  have sub : keep R x ≤ (perp x).prod (perp x) := by
    intro s hs
    exact Prod.mk.inj (show (x ⬝ᵥ s.1,x ⬝ᵥ s.2) = (0,0) from hs.2)
  have n := restrict_count R (hit x)
  unfold rk at n
  rw [LinearMap.range_eq_top.mpr f,finrank_top,show finrank ℂ Two = 2 by
    simp [Two,finrank_prod]] at n
  have le : finrank ℂ (perp x) < finrank ℂ (keep R x) := by
    rw [perp_dim nx]
    unfold keep
    omega
  obtain ⟨y,_,g⟩ := one_hit sub le
  refine ⟨x,y,?_⟩
  rintro ⟨a,b⟩
  obtain ⟨u,hu⟩ := f a
  obtain ⟨v,hv⟩ := g (b - hit y u.val)
  refine ⟨⟨u.val + v.val,R.add_mem u.property v.property.1⟩,Prod.ext ?_ ?_⟩
  · change hit x (u.val + v.val) = a
    rw [map_add,show hit x v.val = 0 from v.property.2,add_zero]
    exact hu
  · change hit y (u.val + v.val) = b
    rw [map_add,show hit y v.val = _ from hv,add_sub_cancel]

abbrev ArraySpace := V →ₗ[ℂ] Mat4

def tile (C D M : Mat4) (s : PlaneRows) : ArraySpace :=
  (dotLeft s.1).smulRight (M * C) + (dotLeft s.2).smulRight (M * D)

theorem tile_eq (C D M : Mat4) (s : PlaneRows) (x : V) :
    tile C D M s x = (hit x s).1 • (M*C) + (hit x s).2 • (M*D) := by
  rw [hit_eq,dotProduct_comm x,dotProduct_comm x]
  rfl

def mixed (L : Submodule ℂ Mat4) (R : Submodule ℂ PlaneRows) (C D : Mat4) :
    Submodule ℂ ArraySpace :=
  Submodule.span ℂ {f | ∃ M ∈ L, ∃ s ∈ R, tile C D M s = f}

theorem mixed_mem {L : Submodule ℂ Mat4} {R : Submodule ℂ PlaneRows}
    {M : Mat4} {s : PlaneRows} (hm : M ∈ L) (hs : s ∈ R) (C D : Mat4) :
    tile C D M s ∈ mixed L R C D :=
  Submodule.subset_span ⟨M,hm,s,hs,rfl⟩

end Rank41.Twv

#print axioms Rank41.Twv.hits_full
#print axioms Rank41.Twv.tile_eq
