import LinkGenerate

/-! # Compatible linear maps from matched pairs -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r} {d : Chart t} (m : Model d)


namespace Model

structure Fits (l : DualX) (K : End ℂ X) : Prop where
  pass : ∀ a x, K (m.B a x) = m.A a (K x)
  first : ∀ x, m.theta d.f (K x) = l (m.right x)
  second : ∀ x, m.theta d.j (K x) = -l (m.left x)

namespace Fits
variable {m} {l r' : DualX} {K J : End ℂ X}

theorem add (u : m.Fits l K) (v : m.Fits r' J) : m.Fits (l+r') (K+J) where
  pass a x := by simp only [LinearMap.add_apply,u.pass,v.pass,map_add]
  first x := by simp only [LinearMap.add_apply,map_add,u.first,v.first]
  second x := by simp only [LinearMap.add_apply,map_add,u.second,v.second,neg_add]

theorem smul (u : m.Fits l K) (a : ℂ) : m.Fits (a • l) (a • K) where
  pass c x := by simp only [LinearMap.smul_apply,u.pass,map_smul]
  first x := by simp only [LinearMap.smul_apply,map_smul,u.first]
  second x := by simp only [LinearMap.smul_apply,map_smul,u.second,smul_neg]

theorem shifted (u : m.Fits l K) (a : V) :
    m.Fits (l.comp (m.A a)) (K.comp (m.B a)) where
  pass b x := by rw [LinearMap.comp_apply,m.commB,u.pass];rfl
  first x := by rw [LinearMap.comp_apply,LinearMap.comp_apply,u.first,m.passR]
  second x := by rw [LinearMap.comp_apply,LinearMap.comp_apply,u.second,m.passL]

theorem unique (u : m.Fits l K) (v : m.Fits l J) : K = J := by
  have z : LinearMap.range (K-J) = ⊥ := by
    apply m.separate
    · rintro _ ⟨x,rfl⟩
      rw [LinearMap.sub_apply,map_sub,u.first,v.first,sub_self]
    · rintro _ ⟨x,rfl⟩
      rw [LinearMap.sub_apply,map_sub,u.second,v.second,sub_self]
    rintro a _ ⟨x,rfl⟩
    exact ⟨m.B a x,by rw [LinearMap.sub_apply,LinearMap.sub_apply,u.pass,v.pass,map_sub]⟩
  exact sub_eq_zero.mp (LinearMap.range_eq_bot.mp z)

end Fits

theorem fit_left : m.Fits (m.theta d.f) m.right :=
  ⟨m.passR,fun _ => rfl,fun x => eq_neg_of_add_eq_zero_right (m.theta_relation x)⟩

theorem fit_right : m.Fits (m.theta d.j) (-m.left) where
  pass a x := by rw [LinearMap.neg_apply,LinearMap.neg_apply,map_neg,m.passL]
  first x := by
    rw [LinearMap.neg_apply,map_neg]
    exact (eq_neg_of_add_eq_zero_right (m.theta_relation x)).symm
  second x := by rw [LinearMap.neg_apply,map_neg]

end Model

end Rank41.Ten

#print axioms Rank41.Ten.Model.Fits.unique
#print axioms Rank41.Ten.Model.fit_left
#print axioms Rank41.Ten.Model.fit_right
