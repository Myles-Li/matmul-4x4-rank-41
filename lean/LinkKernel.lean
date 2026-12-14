import LinkBound

/-! # The four-dimensional kernel of the double contraction -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r} {d : Chart t} (m : Model d)


namespace Model

def project := (m.reduction.comp m.left).prod (m.reduction.comp m.right)

theorem project_range : LinearMap.range m.project = d.firstMatch := by
  rw [← d.second_exact,← m.matched]
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    exact ⟨_,⟨x,rfl⟩,rfl⟩
  rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
  exact ⟨x,rfl⟩

theorem project_at (x : X) (a : V) :
    m.project (m.B a x) = (m.p (m.left x) a, m.p (m.right x) a) := by
  change (m.reduction (m.left (m.B a x)),m.reduction (m.right (m.B a x))) = _
  rw [m.passL,m.passR,m.reduce_shift,m.reduce_shift]

theorem project_kernel : LinearMap.range (m.B.flip m.z) = LinearMap.ker m.project := by
  apply Submodule.eq_of_le_of_finrank_le
  · rintro _ ⟨a,rfl⟩
    change m.project (m.B a m.z) = 0
    rw [m.project_at,m.zeroL,m.zeroR]
    rfl
  let _ := Module.addCommMonoidToAddCommGroup ℂ (M := Datum 40)
  have h := m.project.finrank_range_add_finrank_ker
  rw [m.project_range,d.first_dim,dimX] at h
  rw [LinearMap.finrank_range_of_inj m.free,dimV]
  omega

end Model

end Rank41.Ten

#print axioms Rank41.Ten.Model.project_range
#print axioms Rank41.Ten.Model.project_kernel
