import ExtnRich

/-! # A common denominator plane -/

noncomputable section
namespace Rank41.Extn
open Module Matrix Rank41.Incidence Radial Motion Pencil Filter
variable {n : ℕ} (r : Radial n)

namespace Witness

variable {r} {b : V}

def WithPlane (w : Witness r b) (D : Submodule ℂ T) (v : Witness r b) :=
  v.full ∧ v.rayOf ≠ w.rayOf ∧ ∃ m : Match (reads r b) w.u v.u, LinearMap.range m.P = D

def WithPair (w : Witness r b) (P : Pair) (v : Witness r b) :=
  v.full ∧ v.rayOf ≠ w.rayOf ∧ ∃ m : Match (reads r b) w.u v.u, m.P = P

theorem choose_plane (a : Good r b) (t : Flexible r b)
    (h : Many r b) {w : Witness r b} (d : w.Home) :
    ∃ D, Rich rayOf (WithPlane w D) := by
  have f := Rich.cut h w.rayOf
  obtain ⟨v,hv,nv⟩ := f.some
  obtain ⟨m⟩ := meets a nv d.1
  let G := LinearMap.range m.P
  let H := opposite m.P m.L w.s.l
  have cover (z : Witness r b) (hz : z.full ∧ z.rayOf ≠ w.rayOf) :
      WithPlane w G z ∨ WithPlane w H z := by
    obtain ⟨j⟩ := meets a hz.2 d.1
    have u := mem m hv
    have hit := d.2 _ u (determinant_ne m.free)
    have v := mem j hz.1
    rw [spans_small (X := Quad) (a.unique t.1) v (determinant_ne j.free)] at u
    rcases two_planes m.free j.free (plane m nv) (plane j hz.2) hit u with e|e
    · exact .inl ⟨hz.1,hz.2,⟨j,e⟩⟩
    exact .inr ⟨hz.1,hz.2,⟨j,e⟩⟩
  rcases f.split cover with p|p
  · exact ⟨_,p⟩
  exact ⟨_,p⟩

theorem choose_pair (a : Good r b) (t : Flexible r b) (h : Many r b) :
    ∃ (w v : Witness r b) (m : Match (reads r b) w.u v.u),
      v.full ∧ Rich rayOf (WithPair w m.P) := by
  obtain ⟨w,d⟩ := home a t
  obtain ⟨D,g⟩ := choose_plane a t h d
  obtain ⟨v,hv,_,m,hm⟩ := g.some
  refine ⟨w,v,m,hv,?_⟩
  intro S s
  obtain ⟨z,⟨hz,nz,j,hj⟩,k⟩ := g S s
  exact ⟨z,⟨hz,nz,j.align m.free.left (hj.trans hm.symm)⟩,k⟩

variable {w v : Witness r b} (m : Match (reads r b) w.u v.u)

def Slope (m : Match (reads r b) w.u v.u) (z : Witness r b) (h : ℂ) :=
  ∃ c : ℂ, c ≠ 0 ∧ ∀ x, diagonal (reads r b) w.u (m.P x) =
    c • diagonal (reads r b) z.u (m.L x - h • m.P x)

theorem slope (a : Good r b) (t : Flexible r b) (hv : v.full)
    {z : Witness r b} (hz : WithPair w m.P z) : ∃ h, Slope m z h := by
  obtain ⟨j,hj⟩ := hz.2.2
  have u := mem j hz.1
  rw [spans_small (X := Quad) (a.unique t.1) (mem m hv) (determinant_ne m.free),hj] at u
  have ne := determinant_ne j.free
  rw [hj] at ne
  obtain ⟨c,h,nc,e⟩ := combination m.free.left ne u
  refine ⟨h,c,nc,fun x => ?_⟩
  have eq := j.eq x
  rwa [hj,e,map_smul] at eq

theorem slope_unique (a : Good r b) {z z' : Witness r b} {h : ℂ}
    (hz : Slope m z h) (hz' : Slope m z' h) : z.rayOf = z'.rayOf := by
  obtain ⟨c,nc,e⟩ := hz
  obtain ⟨d,nd,g⟩ := hz'
  by_contra n
  let x := m.L e₁ - h • m.P e₁
  have q : diagonal (reads r b) z.u x = (c⁻¹*d) • diagonal (reads r b) z'.u x := by
    unfold x
    rw [mul_smul,← g, e, inv_smul_smul₀ nc]
  have f := (free' a n).apart _ x q
  have r := m.free.apart h e₁ (sub_eq_zero.mp f)
  exact one_ne_zero (congrArg Prod.fst r : (1:ℂ) = 0)

end Witness
end Rank41.Extn

#print axioms Rank41.Extn.Witness.choose_pair
