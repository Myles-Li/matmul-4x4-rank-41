import TrioOrthogonal

/-! # Four first directions in addition to the readings on the complementary plane -/

noncomputable section
namespace Rank41.Radial.Quint
open Module Matrix Rank41.Incidence Restriction Pencil
open CoefficientRankSum RectangularCompletion Twv

variable {r s : Radial 40} {h k : V}

namespace Trio
variable (a : Trio r s h k)


def strip := firstSlot r ⊓ columnsIn a.outerPlane

def tags := (labels r.F).domRestrict a.strip

theorem strip_size : 6 ≤ finrank ℂ a.strip := by
  have e := Submodule.finrank_sup_add_finrank_inf_eq (firstSlot r) (columnsIn a.outerPlane)
  have d := Submodule.finrank_le (firstSlot r ⊔ columnsIn a.outerPlane : Submodule ℂ Mat4)
  rw [dimM] at d
  rw [first_dim,columns_dim,a.outer_dim] at e
  exact (show ∀ x y : ℕ, x ≤ 16 → x+y = 14+4*2 → 6 ≤ y by intros;omega) _ _ d e

theorem tag_count : 6 ≤ projection a.activeSet a.tags + finrank ℂ a.remaining := by
  let f := (coordinateMap a.activeSet).comp a.tags
  have l : (LinearMap.ker f).map a.strip.subtype ≤ a.remaining := by
    rintro _ ⟨x,m,rfl⟩
    apply a.mem_remaining.mpr
    refine ⟨x.property.2,fun i t => ?_⟩
    rcases Finset.mem_union.mp t with t|t
    · exact congrFun (LinearMap.mem_ker.mp m) ⟨i,t⟩
    exact Pencil2.label_off a.front.cov x.property.1 t
  have b := Submodule.finrank_mono l
  rw [Submodule.finrank_map_subtype_eq] at b
  exact (a.strip_size.trans f.finrank_range_add_finrank_ker.ge).trans (Nat.add_le_add_left b _)

theorem kill_strip {i} (m : i ∈ a.rest) (M : a.strip) : vecMul (a.u i) M.val = 0 := by
  have l : a.outerPlane ≤ perp (a.u i) :=
    sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr (a.zero₀ (a.rest_mem.mp m).1))
      ((Submodule.span_singleton_le_iff_mem _ _).mpr (a.zero₁ (a.rest_mem.mp m).2))
  apply dot_tests
  intro z
  rw [dotProduct_comm,← dotProduct_mulVec]
  exact l (M.property.2 _)

theorem group_first {i} (m : i ∈ a.rest) :
    4 + projection (footprint r (a.basisTest i)) a.tags ≤ rk (oneSide r (a.basisTest i)) := by
  let F := oneSide r (a.basisTest i)
  let T := (atRow (a.u i)).domRestrict (firstSlot r)
  have onto : Function.Surjective T := by
    intro w
    obtain ⟨M,t⟩ := r.eligible_slice a.chosen.eligible (a.nz i) w
    exact ⟨⟨r.adjust M,first_iff.mpr ⟨r.adjust_A M,r.adjust_N M⟩⟩,t⟩
  have sub : LinearMap.ker F ≤ LinearMap.ker T := by
    intro M z
    apply LinearMap.mem_ker.mpr
    apply dot_tests
    intro w
    obtain ⟨B,b⟩ := onto_column (a.nv i) w
    have p := oneSide_dot a.front.cov (r.node_first (a.single i)) M B
    rw [show oneSide r (vecMulVec (a.u i) (a.v i)) M = 0 from z,zero_dotProduct,pairing_swap,pairing_outer,
      ← mulVec_mulVec,show B *ᵥ a.v i = w from b,dotProduct_mulVec,dotProduct_comm] at p
    exact p.symm
  let f := F.comp (a.strip.inclusion (show a.strip ≤ firstSlot r from inf_le_left))
  have l : projection (footprint r (a.basisTest i)) a.tags ≤ rk f := by
    apply rk_mono
    intro M z
    funext j
    have y : weight r (a.basisTest i) j.val * shift r (0,⟨_,M.property.1⟩) j.val = 0 :=
      congrFun z j.val
    rw [shift_eq,Submodule.coe_zero,map_zero,mul_zero,sub_zero] at y
    exact (mul_eq_zero.mp y).resolve_left (belongs.mp j.property).2
  have x : LinearMap.range f ≤ (LinearMap.ker T).map F := by
    rintro _ ⟨M,rfl⟩
    exact ⟨⟨_,M.property.1⟩,a.kill_strip m M,rfl⟩
  have b := l.trans (Submodule.finrank_mono x)
  have p := Twv.balance (LinearMap.ker T) F
  rw [inf_eq_right.mpr sub] at p
  have t := T.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,dimV] at t
  have j := F.finrank_range_add_finrank_ker
  have aux (x y v w b c : ℕ) (z : x ≤ y) (l : y+v = w) (r : 4+w=b) (s : c+v=b) :
      4+x ≤ c := by omega
  exact aux _ _ _ _ _ _ b p t j

end Trio

end Rank41.Radial.Quint

#print axioms Rank41.Radial.Quint.Trio.tag_count
#print axioms Rank41.Radial.Quint.Trio.group_first
