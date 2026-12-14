import BndPencil

/-! # Two independent losses and the opposite column -/

noncomputable section
namespace Rank41.Radial.Bnd
open Module Matrix Rank41.Incidence Restriction Pencil

variable {r s : Radial 40}

theorem two_losses {a b : ℂ} (ab : a ≠ b) {f g : r.G →ₗ[ℂ] ℂ} {u v : V}
    (nf : f ≠ 0) (nv : v ≠ 0) (p : At r a f u) (t : At r b g v)
    (q : V) (l : ∀ x, f (r.watchMove q x) = 0) (e : ∀ x, g (r.watchMove q x) = 0) :
    finrank ℂ (LinearMap.range (r.watchMove q)) + 2 ≤ finrank ℂ r.G := by
  let D := LinearMap.range (r.watchMove q)
  have first : D < LinearMap.ker f := by
    apply lt_of_le_of_ne (by rintro _ ⟨x,rfl⟩; exact l x)
    intro eq
    obtain ⟨x,hx⟩ := normalized_dot nv
    have k : r.imageJ.mkQ (-a • x,x) ∈ LinearMap.ker f := by
      rw [LinearMap.mem_ker,p,neg_smul,neg_add_cancel,zero_dotProduct]
    obtain ⟨y,hy⟩ := eq.ge k
    have h := e y
    rw [hy,t,neg_smul,neg_add_eq_sub,← sub_smul,smul_dotProduct,dotProduct_comm,hx,
      smul_eq_mul,mul_one] at h
    exact ab (sub_eq_zero.mp h).symm
  have second : LinearMap.ker f < ⊤ := by
    apply lt_top_iff_ne_top.mpr
    intro eq
    apply nf
    apply LinearMap.ext
    intro x
    exact show x ∈ LinearMap.ker f from eq.ge Submodule.mem_top
  have d := Submodule.finrank_lt_finrank_of_lt first
  have j := Submodule.finrank_lt_finrank_of_lt second
  rw [finrank_top] at j
  change finrank ℂ D + 2 ≤ finrank ℂ r.G
  omega

theorem reverse_loss (m : r.Mirror s) (small : finrank ℂ r.Q ≤ 4)
    (big : 2 ≤ finrank ℂ (LinearMap.range (r.shared s.p)))
    (loss : finrank ℂ (LinearMap.range (r.watchMove s.p)) + 2 ≤ finrank ℂ r.G) :
    s.HasPair := by
  obtain ⟨u,v,d⟩ := m.front.row
  let Y := r.G ⧸ LinearMap.range (r.watchMove s.p)
  have l := (LinearMap.range (r.watchMove s.p)).finrank_quotient_add_finrank
  change finrank ℂ Y + _ = _ at l
  have p : 0 < finrank ℂ Y := by omega
  have dim : finrank ℂ r.Q ≤ finrank ℂ (LinearMap.range (r.shared s.p)) + finrank ℂ Y := by omega
  rcases low_pencil (X := r.Q) (Y := Y) _ _ _ (r.shadow_shared m.scores u)
    (r.shadow_shared m.scores v) p dim with h | ⟨t,z,h⟩
  · obtain ⟨f,k⟩ := r.lost_of_small ((Nat.add_lt_add_right h _).trans_eq l)
    exact r.last_row m d.ad d.nd k
  let L := (r.shadowQ s.p).comp (r.watchMove (v - t • u))
  have ne : LinearMap.range L ≠ ⊤ := by
    intro top
    obtain ⟨x,hx⟩ := LinearMap.range_eq_top.mp top z
    apply h x
    apply sub_eq_iff_eq_add.mp
    exact (r.watch_linear s.p u v t x).symm.trans hx
  have lt := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr ne)
  rw [finrank_top] at lt
  obtain ⟨f,k⟩ := r.lost_of_small ((Nat.add_lt_add_right lt _).trans_eq l)
  have a : r.score (v - t • u) = -t := by
    rw [map_sub,map_smul,d.ad,d.ae,smul_eq_mul,mul_one,zero_sub]
  have b : r.scoreN (v - t • u) = 1 := by
    rw [map_sub,map_smul,d.ne,d.nd,smul_zero,sub_zero]
  obtain ⟨w,⟨z,al⟩,nw,_⟩ := r.lost_row m a b k
  exact ⟨r.across m t,w,z,fun e => r.axis_ne t (congrArg Subtype.val e),nw,al⟩

end Rank41.Radial.Bnd

#print axioms Rank41.Radial.Bnd.two_losses
#print axioms Rank41.Radial.Bnd.reverse_loss
