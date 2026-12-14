import SevenNet

/-! # Every nonzero cubic in the fiber has rank three -/

noncomputable section
namespace Rank41.Seven
open Module Matrix Rank41.Incidence Rank41.Radial
open Pencil Restriction Twv

variable {C : Submodule ℂ (End ℂ V)} {y : V}

variable {f : V →ₗ[ℂ] End ℂ V}

theorem kill_kernel (h : f ∈ cubic C) {T : End ℂ V} (m : T ∈ LinearMap.range f) :
    LinearMap.ker f ≤ LinearMap.ker T := by
  obtain ⟨v,rfl⟩ := m
  intro x hx
  change f v x = 0
  rw [h.2,show f x = 0 from hx]
  rfl

theorem annihilate (g : Net C y) (h : f ∈ cubic C) {T : End ℂ V}
    (m : T ∈ LinearMap.range f) (v : V) : T v ∈ ann (LinearMap.ker f) := by
  apply ann_iff.mpr
  intro a b
  have p : T ∈ C := by obtain ⟨x,rfl⟩ := m; exact h.1 x
  rw [dotProduct_comm,g.sym _ p,show T a = 0 from kill_kernel h m b,dotProduct_zero]

theorem pencil_rank (g : Net C y) (h : f ∈ center C y) (n : f ≠ 0) :
    3 ≤ rk f := by
  let W := LinearMap.range f
  let : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℂ
  let K := LinearMap.ker f
  have d := f.finrank_range_add_finrank_ker
  rw [dimV] at d
  have p : 0 < finrank ℂ W := positive_sub (mt LinearMap.range_eq_bot.mp n)
  have q : finrank ℂ (ann K) = finrank ℂ W := by
    exact Nat.add_left_cancel ((ann_dim K).trans ((Nat.add_comm _ _).trans d).symm)
  by_contra! l
  have e : finrank ℂ W ≤ 2 := Nat.le_of_lt_succ l
  have inj {T : W} (nz : T ≠ 0) (c : V) (k : T.val c = 0) : c ∈ K := by
    have m := supported h T.property
    have z := g.avoids T.val m.1 (fun u => nz (Subtype.ext u)) m.2
    have a := T.val.finrank_range_add_finrank_ker
    rw [dimV] at a
    unfold rk at z
    have eq : K = LinearMap.ker T.val := Submodule.eq_of_le_of_finrank_le
      (kill_kernel h.1 T.property) (by
        change finrank ℂ (LinearMap.ker T.val) ≤ finrank ℂ (LinearMap.ker f)
        change finrank ℂ (LinearMap.range f) ≤ 2 at e
        omega)
    exact eq.ge k
  obtain ⟨T,m,nt⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (mt LinearMap.range_eq_bot.mp n)
  have z := g.avoids _ (supported h m).1 nt (supported h m).2
  have b : rk T ≤ rk f := rk_mono (fun v mv => kill_kernel h.1 m mv)
  have two : finrank ℂ K = 2 := by
    unfold rk at b z l
    unfold K
    omega
  obtain ⟨a,na⟩ := (Motion.proper K (by intro v; rw [v,finrank_top,dimV] at two; contradiction)).1
  obtain ⟨b,nb⟩ := (Motion.proper (K ⊔ ray a) (by
    intro e
    have u := (K.finrank_add_le_finrank_add_finrank (ray a)).trans (Nat.add_le_add two.le (dim_ray a))
    rw [e,finrank_top,dimV] at u
    contradiction)).1
  let : AddCommGroup (ann K) := Module.addCommMonoidToAddCommGroup ℂ
  let E (v : V) : W →ₗ[ℂ] ann K := ((LinearMap.applyₗ v).domRestrict W).codRestrict _
    (fun u => annihilate g h.1 u.property v)
  rcases singular_member (E a) (E b) p q.le with ⟨u,nu,r⟩|⟨c,u,nu,r⟩
  · exact na (inj nu a (congrArg Subtype.val r))
  have w : b-c • a ∈ K := inj nu _ (by
    rw [map_sub,map_smul,show u.val b = c • u.val a from congrArg Subtype.val r,sub_self])
  exact nb (Submodule.mem_sup.mpr ⟨_,w,_,(ray a).smul_mem c (in_ray a),sub_add_cancel _ _⟩)

end Rank41.Seven

#print axioms Rank41.Seven.pencil_rank
