import ExtnSparse

/-! # Avoidance of sparse words on the initial plane -/

noncomputable section
namespace Rank41.Extn
open Module Matrix Rank41.Incidence Radial Motion Pencil Filter
variable {n : ℕ} (r : Radial n)

variable {r} {b : V} {B : r.pairSpace} {I : Set (Fin n)} {l : Form}

theorem Restricts.allows (h : Restricts r b I l) (a : Good r b)
    (t : Travels r b (scope r I)) (m : B ∈ r.onPlane b)
    (f : LinearMap.range (r.shot b B) ≤ scope r I)
    (s : SquareOf (heat r b B)) (k : LinearMap.ker s.l = LinearMap.ker l) :
    Allows r b B s 0 := by
  obtain ⟨W,w,n⟩ := a.other m
  obtain ⟨j⟩ := companion (a.plays m) (a.plays w) s
  obtain ⟨z,dec⟩ := j.room (a.plays m) (a.plays w) n
  intro c
  obtain ⟨C,hC,v⟩ := t _ f c
  let J := (energy r b).comp (variation r b c B C)
  have sub : LinearMap.range J ≤ a.room.K := by
    rintro _ ⟨x,rfl⟩
    exact ⟨_,(sup_le r.real_sub inf_le_left) (v x),rfl⟩
  obtain ⟨v',f',g,e⟩ := dec J sub
  let G := heat r b W z
  have e' (x) : J x = rowsAt head (v' x) + (f' x • heat r b B s.x + g x • G) := e x
  have g0 (x) (hx : x ∈ joint s.l j.p) : G x = 0 := by
    unfold G
    rw [heat_swap,j.eq,joint_left hx,joint_right hx,zero_smul,zero_smul,add_zero]; rfl
  refine ⟨_,hC,v',f',g,s.l.smulRight (G s.x),?_,?_⟩
  · intro x hx
    rw [LinearMap.smulRight_apply,joint_left hx,zero_smul]
  intro x
  obtain ⟨u,hu⟩ := h _ (v x)
  have d (y : T) (hy : s.l y = 0) :
      g x • G y = vecMulVec y.1 (u - v' x) := by
    have hl : l y = 0 := (show y ∈ LinearMap.ker l by rw [← k]; exact hy)
    have eq : J x y = vecMulVec y.1 u := hu _ hl
    rw [e',LinearMap.add_apply,rowsAt_apply,LinearMap.add_apply,LinearMap.smul_apply,
      LinearMap.smul_apply,s.eq,hy,zero_smul,smul_zero,smul_zero,zero_add] at eq
    rw [vecMulVec_sub]
    exact eq_sub_of_add_eq' eq
  have un : u - v' x = 0 := by
    by_contra nz
    apply Nat.not_le_of_lt (joint_dim s.l j.p)
    apply small_tail _ (a := 0)
    intro y hy
    apply column_ray (v := 0) _ nz
    rw [← d y (joint_left hy),g0 y hy,smul_zero,vecMulVec_zero]
  change J x = _
  rw [e']
  congr 2
  apply LinearMap.ext
  intro y
  have eq := d (y-s.l y • s.x) (by rw [map_sub,map_smul,s.unit,smul_eq_mul,mul_one,sub_self])
  rw [un,vecMulVec_zero,map_sub,map_smul,smul_sub,sub_eq_zero] at eq
  exact eq

theorem Good.clear (a : Good r b) (t : Flexible r b) (m : B ∈ r.onPlane b) (nB : B ≠ 0) :
    Clear r b (rightWord r B) := by
  intro I narrow f
  rw [diagonal_shot] at f
  have sub : LinearMap.range (r.shot b B) ≤ scope r I := by
    intro x hx
    obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp (f hx)
    have k := (r.simult.add_mem_iff_right (r.real_sub hu.1)).mp (r.shot_simult a.cov m hx)
    exact Submodule.add_mem_sup hu.1 ⟨k,hv⟩
  obtain ⟨l,h⟩ := narrow.restricts a.cov
  obtain ⟨s,k⟩ := h.square a m nB sub
  obtain ⟨Q,q,nq⟩ := a.nonempty t.1
  exact nq ((h.allows a (t.2 I) m sub s k).rigid a m nB q.1 ((a.respects_all m).2 _ q))

end Rank41.Extn

#print axioms Rank41.Extn.Good.clear
