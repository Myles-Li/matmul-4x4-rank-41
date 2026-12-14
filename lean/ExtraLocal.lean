import ExtraNormalized
import ExtnTravel

/-! # A simultaneous physical part on all planes -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter

variable {n : ℕ} {r : Radial n} {b : V} {B : r.pairSpace} {w : Words n}


namespace Split
variable (s : Split r)

def H (b : V) (B : r.pairSpace) : T →ₗ[ℂ] Mat4 := s.body.comp (r.shot b B)

theorem H_eq (g : r.Covered) (m : B ∈ r.onPlane b) (x : T) :
    send r.F r.X (s.H b B x) + s.coefficient b B x • s.k = r.shot b B x :=
  (s.decomp (r.shot_simult g m ⟨x,rfl⟩)).2

theorem H_row (g : r.Covered) (h : s.Ready) (m : B ∈ r.onPlane b) (x : T) :
    vecMul r.y (s.H b B x) = 0 ∧ vecMul b (s.H b B x) = 0 :=
  ⟨(s.decomp (r.shot_simult g m ⟨x,rfl⟩)).1,
    LinearMap.congr_fun ((s.balanced g m).zero (h _).red) x⟩

theorem thin_sum (g : r.Covered) (h : s.Ready) (m : B ∈ r.onPlane b) :
    LinearMap.range (r.shot b B) ≤ r.thin b ⊔ line s.k := by
  rintro _ ⟨x,rfl⟩
  obtain ⟨a,d⟩ := s.H_row g h m x
  apply Submodule.mem_sup.mpr
  refine ⟨_,⟨⟨_,a,rfl⟩,?_⟩,_,Submodule.mem_span_singleton.mpr ⟨_,rfl⟩,s.H_eq g m x⟩
  change vecMul b (r.splitWord (send r.F r.X (s.H b B x))) = 0
  rw [r.splitWord_eq,d]

theorem tied (g : r.Covered) (h : s.Ready) (m : B ∈ r.onPlane b) :
    Tied (s.K b) (s.coefficient b B) :=
  (s.balanced g m).tied (h _).red

theorem heat_value (g : r.Covered) (h : s.Ready) (m : B ∈ r.onPlane b) (x y : T) :
    heat r b B x y = s.coefficient b B x • s.K b y.1 := by
  have u := r.shot_simult g m (show r.shot b B x ∈ LinearMap.range (r.shot b B) from ⟨_,rfl⟩)
  rw [heat_apply,energy_apply,r.read_panel u,s.act g u,
    show vecMul b (s.body (r.shot b B x)) = 0 from (s.H_row g h m x).2,vecMulVec_zero,zero_add]
  rfl

theorem radial_zero (u v : ℂ) : s.coefficient b B (radial u v) = 0 :=
  s.kills _ (radial_real r b B u v)

end Split

end Rank41.Extra

#print axioms Rank41.Extra.Split.thin_sum
#print axioms Rank41.Extra.Split.heat_value
