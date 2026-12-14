import DoubleCenter

/-! # The matching space in degree three has dimension at most twelve -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r}


theorem covered_bound {X Y : Type} [AddCommMonoid X] [AddCommMonoid Y]
    [Module ℂ X] [Module ℂ Y] [Module.Finite ℂ X]
    (S : Submodule ℂ X) (H : Submodule ℂ Y) (L : X →ₗ[ℂ] Y)
    (h : H ≤ S.map L) : finrank ℂ H ≤ finrank ℂ S := by
  let _ := Module.addCommMonoidToAddCommGroup ℂ (M := X)
  let _ := Module.addCommMonoidToAddCommGroup ℂ (M := Y)
  exact (Submodule.finrank_mono h).trans (Submodule.finrank_map_le _ _)

namespace Chart
variable (d : Chart t)

theorem core_bound : finrank ℂ d.corePairs ≤ 1 := by
  by_contra! k
  obtain ⟨a,b,l⟩ := t.comm_two d.no (by rw [d.dim];decide)
  let C := LinearMap.ker (t.comm a b)
  have h : d.corePairs ≤ C.prod C := by
    rintro ⟨u,v⟩ m
    exact d.core_comm m a b
  have z := (t.comm a b).finrank_range_add_finrank_ker
  rw [d.dim] at z
  unfold rk at l
  obtain ⟨s,n,x,u,p⟩ := proportional h (by omega) (by unfold C; omega)
  exact d.no_core_line n u p

theorem center_cover :
    centered d.thirdMatch r.y ≤ d.corePairs.map ((place t).prodMap (place t)) := by
  rintro ⟨f,g⟩ h
  have m := (match_iff.mp h.1).1
  have k : (f r.y,g r.y) = (0,0) := h.2
  obtain ⟨u,_,rfl⟩ := d.from_center (f := f) ⟨m.1,congrArg Prod.fst k⟩
  obtain ⟨v,_,rfl⟩ := d.from_center (f := g) ⟨m.2,congrArg Prod.snd k⟩
  exact ⟨(u,v),h,rfl⟩

theorem third_match_bound : finrank ℂ d.thirdMatch ≤ 12 := by
  let _ := tensor_finite (n := 40)
  have m := (covered_bound _ _ _ d.center_cover).trans d.core_bound
  exact (match_bound r.y).trans (Nat.add_le_add d.second_bound m)

end Chart

end Rank41.Ten

#print axioms Rank41.Ten.Chart.core_bound
#print axioms Rank41.Ten.Chart.third_match_bound
