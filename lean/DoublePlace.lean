import DoubleMatch

/-! # The first two kernels of matching -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r}


def fieldMap (t : Twv.Frame r) : r.pairSpace →ₗ[ℂ] Tensor 40 where
  toFun := t.field
  map_add' u v := LinearMap.ext fun a => by
    simp only [LinearMap.add_apply,t.field_eq,map_add]
  map_smul' c u := LinearMap.ext fun a => by
    simp only [LinearMap.smul_apply,t.field_eq,map_smul,RingHom.id_apply]

def place (t : Twv.Frame r) : r.pairSpace →ₗ[ℂ] V →ₗ[ℂ] Tensor 40 where
  toFun u := (fieldMap t).comp (t.A.flip u)
  map_add' u v := LinearMap.ext fun a => by
    simp only [LinearMap.add_apply,LinearMap.comp_apply,LinearMap.flip_apply,map_add]
  map_smul' c u := LinearMap.ext fun a => by
    simp only [LinearMap.smul_apply,LinearMap.comp_apply,LinearMap.flip_apply,map_smul,
      RingHom.id_apply]

theorem place_at (t : Twv.Frame r) (u : r.pairSpace) (a : V) :
    place t u a = t.field (t.A a u) := rfl

theorem place_inj (t : Twv.Frame r) : Function.Injective (place t) := by
  intro u v h
  have e := LinearMap.congr_fun (LinearMap.congr_fun h t.b) t.b
  rw [place_at,place_at,t.normalized,t.normalized,t.field_b,t.field_b] at e
  exact t.base_inj e

namespace Chart
variable (d : Chart t)

theorem kernel_two : finrank ℂ (centered d.secondMatch r.y) ≤ 3 := by
  let _ := Module.addCommMonoidToAddCommGroup ℂ (M := Twins (Datum 40))
  let _ := tensor_finite (n := 40)
  let L := (fieldMap t).prodMap (fieldMap t)
  have h : centered d.secondMatch r.y ≤ d.stepSpace.map L := by
    rintro ⟨a,b⟩ ⟨p,k⟩
    have q := (match_iff.mp p).1
    have e : (a r.y,b r.y) = (0,0) := k
    obtain ⟨u,rfl⟩ := t.exact_field d.two ((t.pool_iff _).mp q.1).1 (congrArg Prod.fst e)
    obtain ⟨v,rfl⟩ := t.exact_field d.two ((t.pool_iff _).mp q.2).1 (congrArg Prod.snd e)
    exact ⟨_,d.step_match p,rfl⟩
  exact (Submodule.finrank_mono h).trans ((Submodule.finrank_map_le _ _).trans d.three)

theorem second_bound : finrank ℂ d.secondMatch ≤ 11 :=
  (match_bound r.y).trans (Nat.add_le_add d.first_dim.le d.kernel_two)

end Chart

end Rank41.Ten

#print axioms Rank41.Ten.place_inj
#print axioms Rank41.Ten.Chart.second_bound
