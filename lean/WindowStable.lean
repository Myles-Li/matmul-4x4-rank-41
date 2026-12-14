import WindowRank

/-! # Stability of the seven-dimensional space of starting tests -/

noncomputable section
namespace Rank41.Radial
open Module Matrix Rank41.Incidence
variable {n : ℕ} (r : Radial n)

open Restriction Pencil


theorem ports_inj {h} (g : r.Strong) (p : r.RowChain h) (m : n ≤ 38 + r.I.card)
    (high : 10 ≤ finrank ℂ r.retained) : Function.Injective (r.ports h) := by
  have d : r.I.card + finrank ℂ r.activeSpace = n := by
    simpa only [Fintype.card_fin] using dim_off r.I
  have a := r.ports_rank h g p
  have b := (r.ports h).finrank_range_add_finrank_ker
  have c : finrank ℂ r.Source ≤ 40 := by
    unfold Source
    rw [finrank_prod,finrank_prod,finrank_self]
    omega
  exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp
    ((show ∀ s t u v : ℕ, 10 ≤ s → 4*s ≤ t → t+u=v → v ≤ 40 → u=0
      by intros; omega) _ _ _ _ high a b c))

theorem ports_link {h} (g : r.Covered) (p : r.RowChain h) (inj : Function.Injective (r.ports h))
    {b : V} (m : Respects r.F r.X (vecMulVec r.x b)) :
    r.scale r.P (r.face (vecMulVec r.x b)) = r.face (vecMulVec r.p b) := by
  let M := vecMulVec r.p b
  let w := r.blockWord ⟨_,r.face_mem m⟩ 1
  obtain ⟨s,t⟩ := r.ports_first h g p M
  have k : r.ports h (w,0,0) = scan r.window (h 0) M := by
    rw [ports_value,zero_smul,zero_smul,zero_add,add_zero,show w = _ from rfl,
      r.port_scan g p m,← r.scan_link p.e0 g]
  have u := congrArg Prod.snd (inj (k.trans t.symm))
  have res := g M (congrArg Prod.fst u.symm) (congrArg Prod.snd u.symm)
  let v := r.blockWord ⟨_,r.face_mem res⟩ 0
  have z : r.ports h (v,0,0) = scan r.window (h 0) M := by
    rw [ports_value,zero_smul,zero_smul,zero_add,add_zero,show v = _ from rfl,r.port_scan g p res]
  exact congrArg Subtype.val (congrArg Prod.fst (inj (k.trans z.symm)))

theorem seven_stable (g : r.Strong) (m : n ≤ 38 + r.I.card) (gr : r.Graph)
    (d : finrank ℂ r.H = 3) (e : finrank ℂ r.E = 3) (j : finrank ℂ r.J ≤ 5)
    (f : 7 ≤ finrank ℂ r.pairSpace) {C} (z : C ∈ r.thirdPanel) :
    r.nextTest C ∈ r.thirdPanel := by
  apply r.window_stable (r.window_size g.cov e j) _ z
  by_contra! big
  obtain ⟨h,p⟩ := r.four_rows gr d f
  have inj := r.ports_inj g p m big
  obtain ⟨b,u,w,k,nb⟩ := common_zero_three r.score r.scoreN (dotLeft r.v)
  have t := g.cov (vecMulVec r.x b) u w
  have a := r.two_normals nb k (r.new_normal t (r.ports_link g.cov p inj t))
  omega

end Rank41.Radial

#print axioms Rank41.Radial.seven_stable
