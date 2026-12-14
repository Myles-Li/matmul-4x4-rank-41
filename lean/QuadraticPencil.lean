import PencilRestriction
import TwoMap

/-! # An elementary singularity test for a quadratic matrix pencil -/

noncomputable section
namespace Rank41.PlanePencil
open Module Matrix Rank41.Incidence

open Filter Motion Pencil


theorem quadratic_singular (A B C : Op) (h : Function.Injective C)
    (a : ∀ t : ℂ, Function.Injective (A + t • B + (t*t) • C)) : False := by
  let f : End ℂ (V × V) := (LinearMap.fst ℂ V V).prod (-(B.coprod C))
  let g : End ℂ (V × V) := (LinearMap.snd ℂ V V).prod (A.comp (LinearMap.fst ℂ V V))
  have p : 0 < finrank ℂ (V × V) := by rw [finrank_prod,dimV]; decide
  rcases singular_member f g p le_rfl with ⟨⟨x,y⟩,ne,z⟩ | ⟨t,⟨x,y⟩,ne,z⟩
  · have e : x = 0 := congrArg Prod.fst z
    have b : -(B x + C y) = 0 := congrArg Prod.snd z
    rw [e,map_zero,zero_add,neg_eq_zero] at b
    exact ne (Prod.ext e (h (b.trans (map_zero _).symm)))
  have u : y = t • x := congrArg Prod.fst z
  have v : A x = t • -(B x + C y) := congrArg Prod.snd z
  have w : x = 0 := by
    apply a t
    rw [map_zero,LinearMap.add_apply,LinearMap.add_apply,LinearMap.smul_apply,
      LinearMap.smul_apply,v,u,map_smul,smul_neg,smul_add,smul_smul]
    abel
  exact ne (Prod.ext w (by rw [u,w,smul_zero]; rfl))

theorem full_slice {z w : V} {A : FieldMap} (f : FullAt z A) (s : SimpleAt z A)
    (common : ∀ b, b ⬝ᵥ z = 0 → b ⬝ᵥ w = 0 → A b = 0)
    {b : V} (hz : b ⬝ᵥ z = 0) (hw : b ⬝ᵥ w = 1) : Function.Injective (A b) := by
  apply f.injective s (restricted_mem hz)
  intro t
  obtain ⟨c,q,n⟩ := f.some_map
  have k := common (c - (c ⬝ᵥ w) • b) (by
    rw [sub_dotProduct,q,smul_dotProduct,hz,smul_zero,sub_self]) (by
    rw [sub_dotProduct,smul_dotProduct,hw,smul_eq_mul,mul_one,sub_self])
  rw [map_sub,map_smul,t,smul_zero,sub_zero] at k
  exact n k

theorem transverse {z w : V} {A B : FieldMap} (nz : z ≠ 0) (nw : w ∉ Submodule.span ℂ {z})
    (fb : FullAt w B) (sb : SimpleAt w B)
    (line : ∀ t : ℂ, FullAt (z+t • w) (A+t • B) ∧ SimpleAt (z+t • w) (A+t • B)) :
    ∃ b, b ⬝ᵥ z = 0 ∧ b ⬝ᵥ w = 0 ∧ (A b ≠ 0 ∨ B b ≠ 0) := by
  by_contra! bad
  obtain ⟨d,e,p⟩ := tests nz nw
  have m := full_slice (w := z) fb sb (fun b a c => (bad b c a).2) p.nd p.ad
  apply quadratic_singular (A e) (B e - A d) (-(B d))
  · intro x y k
    exact m (neg_inj.mp k)
  intro t
  have common (b) (c : b ⬝ᵥ (z+t • w) = 0) (h : b ⬝ᵥ w = 0) : (A+t • B) b = 0 := by
    rw [dotProduct_add,dotProduct_smul,h,smul_zero,add_zero] at c
    rw [LinearMap.add_apply,LinearMap.smul_apply,(bad b c h).1,(bad b c h).2,smul_zero,add_zero]
  have q : (e - t • d) ⬝ᵥ (z+t • w) = 0 := by
    rw [sub_dotProduct,smul_dotProduct,dotProduct_add,dotProduct_add,dotProduct_smul,
      dotProduct_smul,p.ad,p.ae,p.nd,p.ne,smul_zero,smul_eq_mul,smul_eq_mul]
    ring
  have k := full_slice (line t).1 (line t).2 common q (by
    rw [sub_dotProduct,smul_dotProduct,p.ne,p.nd,smul_zero,sub_zero])
  rwa [LinearMap.add_apply,LinearMap.smul_apply,map_sub,map_smul,map_sub,map_smul,
    smul_sub,smul_smul,show A e - t • A d + (t • B e - (t*t) • B d) =
      A e + t • (B e - A d) + (t*t) • -(B d) from by rw [smul_sub,smul_neg]; abel] at k

end Rank41.PlanePencil

#print axioms Rank41.PlanePencil.quadratic_singular
#print axioms Rank41.PlanePencil.transverse
