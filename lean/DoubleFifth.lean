import DoubleLift

/-! # Twelve independent matching pairs in degrees three to five -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r}


namespace Chart
variable (d : Chart t)

theorem quadratics (p : Table d) : Matching p.equations 0 t.pool d.decode d.secondMatch where
  into _ h := (d.restore (p.inside h)).1
  faith _ h := (d.restore (p.inside h)).2
  into_pair _ h _ k u := match_iff.mpr
    ⟨⟨(d.restore (p.inside h)).1,(d.restore (p.inside k)).1⟩,
      fun a => d.paired_row (d.tensor_row (p.inside h) a)
        (d.tensor_row (p.inside k) a) (u.downward a)⟩

set_option maxHeartbeats 600000 in
theorem fifth_lower : 12 ≤ finrank ℂ d.fifthMatch := by
  let _ := tensor_finite (n := 40)
  let _ := finite_VHom (X := Tensor 40)
  let _ := finite_VHom (X := V →ₗ[ℂ] Tensor 40)
  exact (d.quadratics (Classical.choice d.table)).lift.lift.lift.lower

end Chart

variable {X : Type} [AddCommMonoid X] [Module ℂ X] [Module.Finite ℂ X]
    {S : Submodule ℂ (V →ₗ[ℂ] X)} {C : Submodule ℂ (X × X)}

omit [Module.Finite ℂ X] in
theorem match_into {a : V} : (matchIn S C).map (both X a) ≤ C := by
  rintro _ ⟨x,h,rfl⟩
  exact (match_iff.mp h).2 a

theorem match_stable {a : V} (z : ∀ f ∈ S, f a = 0 → f = 0) :
    finrank ℂ ((matchIn S C).map (both X a)) = finrank ℂ (matchIn S C) := by
  let _ := Module.addCommMonoidToAddCommGroup ℂ (M := X)
  have h : matchIn S C ⊓ LinearMap.ker (both X a) = ⊥ := by
    apply bot_unique
    rintro ⟨x,y⟩ ⟨u,v⟩
    have p := (match_iff.mp u).1
    have k : (x a,y a) = (0,0) := v
    exact Prod.ext (z x p.1 (congrArg Prod.fst k)) (z y p.2 (congrArg Prod.snd k))
  have b := balance (matchIn S C) (both X a)
  rwa [h,finrank_bot,add_zero] at b

end Rank41.Ten

#print axioms Rank41.Ten.Chart.fifth_lower
#print axioms Rank41.Ten.match_stable
