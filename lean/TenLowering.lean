import TenMultiply

/-! # The equations are preserved under contraction -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r}


theorem down_inj (n : ℕ) : Function.Injective (down n) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro f h
  obtain ⟨p,k⟩ := (binary (n+1)).subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (binary (n+1)).subtype_injective)
  have kp (u : binary (n+1)) : p ((binary (n+1)).subtype u) = u := LinearMap.congr_fun k u
  let w := f.comp p
  have test (b : V) (x : binary n) : w (byLetter b x.val) = 0 := by
    change f (p ((binary (n+1)).subtype (up n b x))) = 0
    rw [kp]
    exact LinearMap.congr_fun (LinearMap.congr_fun h b) x
  have edge (L : Ring4 →ₗ[ℂ] Duo) (m : ∀ x ∈ forms n, L x ∈ binary n)
      (a : ∀ x b, L (x * letter b) = byLetter b (L x)) {z : Ring4}
      (u : z ∈ forms (n+1)) : w (L z) = 0 := by
    apply forms_induction u
    · intro x l b
      rw [a]
      exact test b ⟨L x,m x l⟩
    intro x y hx hy
    rw [map_add,map_add,hx,hy,zero_add]
  apply LinearMap.ext
  intro x
  have l := edge (LinearMap.inl ℂ Ring4 Ring4)
    (fun _ q => ⟨q,(forms n).zero_mem⟩) (fun a b => Prod.ext rfl (zero_mul _).symm)
    x.property.1
  have z := edge (LinearMap.inr ℂ Ring4 Ring4)
    (fun _ q => ⟨(forms n).zero_mem,q⟩) (fun a b => Prod.ext (zero_mul _).symm rfl)
    x.property.2
  have eq : w x.val = 0 := by
    change w (x.val.1,0) = 0 at l
    change w (0,x.val.2) = 0 at z
    simpa only [Prod.mk_add_mk,add_zero,zero_add] using
      (map_add w (x.val.1,0) (0,x.val.2)).trans (by rw [l,z,add_zero])
  change f (p ((binary (n+1)).subtype x)) = 0 at eq
  rw [kp] at eq
  exact eq

namespace Equations
variable (e : Equations)

theorem four_shift (b : V) (u v : Duo) :
    byLetter b (e.applyFour (u,v)) = e.applyFour (byLetter b u,byLetter b v) := by
  rw [four_eq,four_eq,map_add]
  apply Prod.ext <;> simp only [combine,byLetter,LinearMap.coe_mk,AddHom.coe_mk,
    Prod.fst_add,Prod.snd_add] <;> ring

theorem down_solution {n : ℕ} {f : FormsDual (n+1+2)} (m : f ∈ e.solutions (n+1))
    (b : V) : down (n+2) f b ∈ e.solutions n := by
  rw [e.sol_iff]
  intro a
  let q : sources (n+1) :=
    ⟨(byLetter b a.val.1,byLetter b a.val.2),
      byLetter_mem b a.property.1,byLetter_mem b a.property.2⟩
  have eq : up (n+2) b (e.generators n a) = e.generators (n+1) q :=
    Subtype.ext (e.four_shift b _ _)
  rw [down_at,eq]
  exact (e.sol_iff _).mp m q

end Equations

end Rank41.Ten

#print axioms Rank41.Ten.down_inj
#print axioms Rank41.Ten.Equations.down_solution
