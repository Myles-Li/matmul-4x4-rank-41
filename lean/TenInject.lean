import TenBounds

/-! # A single contraction determines each fourth or fifth tensor -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r}


namespace System
variable (g : System t)
include g

theorem fourth_zero {f : V →ₗ[ℂ] V →ₗ[ℂ] Tensor 40}
    (h : f ∈ fourth t) (k : f r.y = 0) : f = 0 := by
  have j (a : V) : f a ∈ central t.pool r.y :=
    ⟨h.1 a,show f a r.y = 0 by rw [h.2,k];rfl⟩
  obtain ⟨u,m,w⟩ := g.first_center (j t.b)
  have p (a : V) : (∀ c d, t.comm c d (t.A a u) = 0) ∧
      ∀ b c, f a b c = t.base (t.A c (t.A b (t.A a u))) := by
    obtain ⟨v,l,i⟩ := g.first_center (j a)
    have q : v = t.A a u := t.base_inj (by
      simpa only [i,w,t.normalized] using
        LinearMap.congr_fun (h.2 a t.b) t.b)
    rw [← q]
    exact ⟨l,i⟩
  have z := g.no_fourth u (fun a b e => (p e).1 a b)
  exact LinearMap.ext fun a => LinearMap.ext fun b => LinearMap.ext fun c => by
    rw [(p a).2,z,map_zero,map_zero,map_zero,map_zero];rfl

theorem fifth_zero {f : V →ₗ[ℂ] V →ₗ[ℂ] V →ₗ[ℂ] Tensor 40}
    (h : f ∈ fifth t) (k : f r.y = 0) : f = 0 := by
  exact LinearMap.ext fun a => g.fourth_zero (h.1 a) (by rw [h.2,k];rfl)

end System

end Rank41.Ten

#print axioms Rank41.Ten.System.fourth_zero
#print axioms Rank41.Ten.System.fifth_zero
