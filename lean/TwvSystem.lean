import TwvRows

/-! # Extending the two radial conditions -/

noncomputable section
namespace Rank41.Twv
open Module Matrix Rank41.Incidence Rank41.Radial
variable {n : ℕ} {r : Radial n}


namespace Frame
variable (t : Frame r)

abbrev Triples (r : Radial n) := r.pairSpace × Mat4 × Mat4

def sys : Submodule ℂ (Triples r) where
  carrier := {v | vecMul r.y v.2.1 = t.R r.X v.1 ∧ vecMul r.y v.2.2 = t.R r.P v.1 ∧
    send r.F r.P v.2.1 + r.scale r.P (t.lift r.x v.1) =
      send r.F r.X v.2.2 + t.lift r.p v.1}
  zero_mem' := by simp
  add_mem' := by
    rintro ⟨a,B,C⟩ ⟨d,E,F⟩ ⟨p,q,h⟩ ⟨s,u,g⟩
    dsimp only at *
    change vecMul r.y (B + E) = t.R r.X (a + d) ∧ vecMul r.y (C + F) = t.R r.P (a + d) ∧
      send r.F r.P (B + E) + r.scale r.P (t.lift r.x (a + d)) =
        send r.F r.X (C + F) + t.lift r.p (a + d)
    refine ⟨by rw [vecMul_add,p,s,map_add],by rw [vecMul_add,q,u,map_add],?_⟩
    rw [map_add,map_add,map_add,map_add,map_add,add_add_add_comm,h,g,add_add_add_comm]
  smul_mem' := by
    rintro z ⟨a,B,C⟩ ⟨p,q,h⟩
    dsimp only at *
    change vecMul r.y (z • B) = t.R r.X (z • a) ∧ vecMul r.y (z • C) = t.R r.P (z • a) ∧
      send r.F r.P (z • B) + r.scale r.P (t.lift r.x (z • a)) =
        send r.F r.X (z • C) + t.lift r.p (z • a)
    exact ⟨by rw [vecMul_smul,p,map_smul],by rw [vecMul_smul,q,map_smul],
      by rw [map_smul,map_smul,map_smul,map_smul,map_smul,← smul_add,h,smul_add]⟩

def lead : t.sys →ₗ[ℂ] r.pairSpace := (LinearMap.fst ℂ _ _).domRestrict t.sys
def left : t.sys →ₗ[ℂ] Mat4 := ((LinearMap.fst ℂ _ _).comp
  (LinearMap.snd ℂ _ _)).domRestrict t.sys
def right : t.sys →ₗ[ℂ] Mat4 := ((LinearMap.snd ℂ _ _).comp
  (LinearMap.snd ℂ _ _)).domRestrict t.sys

def w : t.sys →ₗ[ℂ] Words n :=
  (send r.F r.X).comp t.left + (t.lift r.x).comp t.lead

theorem initial (v : t.sys) :
    vecMul r.y (t.left v) = t.R r.X (t.lead v) ∧
    vecMul r.y (t.right v) = t.R r.P (t.lead v) := ⟨v.property.1,v.property.2.1⟩

theorem w_eq (v : t.sys) :
    t.w v = send r.F r.X (t.left v) + t.lift r.x (t.lead v) := rfl

theorem w_shift (v : t.sys) :
    r.scale r.P (t.w v) = send r.F r.X (t.right v) + t.lift r.p (t.lead v) := by
  rw [t.w_eq,map_add,r.scale_x _ (r.g.pure_respects r.pure)]
  exact v.property.2.2

theorem w_off (v : t.sys) {i : Fin n} (hi : i ∈ r.I) : t.w v i = 0 := by
  rw [t.w_eq,Pi.add_apply,t.lift_off _ _ hi,send_apply,r.silent _ hi,zero_mul,zero_add]

def seed : r.pairSpace →ₗ[ℂ] t.sys where
  toFun u := ⟨(0,u.val,r.mate u),by
    change vecMul r.y u.val = t.R r.X 0 ∧ vecMul r.y (r.mate u) = t.R r.P 0 ∧
      send r.F r.P u.val + r.scale r.P (t.lift r.x 0) =
        send r.F r.X (r.mate u) + t.lift r.p 0
    simp [(r.pair_rows (r.mate_eq u)).1,(r.pair_rows (r.mate_eq u)).2,r.mate_eq]⟩
  map_add' a b := by apply Subtype.ext; simp
  map_smul' z a := by apply Subtype.ext; simp

end Frame

end Rank41.Twv

#print axioms Rank41.Twv.Frame.w_shift
