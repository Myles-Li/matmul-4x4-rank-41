import CubChain

/-! # Exchange for the variation of an invisible first matrix -/

noncomputable section
namespace Rank41.Cub
open Module Matrix Rank41.Incidence
open CoefficientRankSum RectangularCompletion Restriction Pencil
open scoped Classical

variable {r : Radial 40} {D : Submodule ℂ V} {z t w : perp r.y} {x y : r.E}

theorem chain_exchange {M N L J H G B C K : Mat4}
    (m : Respects r.F r.X M) (n : Respects r.F r.X N)
    (l : Respects r.F r.X L)
    (p : send r.F r.X H = send r.F N B + send r.F M C)
    (q : send r.F r.X G = send r.F J B + send r.F L C)
    (u : send r.F M B = 0) (v : send r.F L B = send r.F r.X K) :
    L * H = N * K + M * G := by
  have e := congrArg (r.decode M) q
  rw [r.decode_x M m,map_add,r.decode_exchange M J,u,map_zero,zero_add] at e
  rw [← r.decode_x L l,p,map_add,r.decode_exchange L N,v,r.decode_x N n,
    r.decode_exchange L M,← e]

theorem ray_apply {M : Mat4} {a v : V} (e : M *ᵥ z.val ∈ ray a) (m : v ∈ ray z.val) :
    M *ᵥ v ∈ ray a := by
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp m
  rw [mulVec_smul]
  exact (ray a).smul_mem _ e

namespace At
variable (p : At r D z w x)
include p

theorem flat_test {u a : V} (h : u ∈ perp r.y)
    (small : ∀ b : flatDomain r z w x, flatActs r z w x b *ᵥ u ∈ ray a) : u ∈ D := by
  by_contra q
  have l : D ⊔ ray u = perp r.y := by
    have b : D < D ⊔ ray u := lt_of_le_of_ne le_sup_left
      (fun e => q ((sup_eq_left.mp e.symm) (in_ray _)))
    have t := Submodule.finrank_lt_finrank_of_lt b
    rw [p.path.dim] at t
    exact Submodule.eq_of_le_of_finrank_le
      (sup_le p.path.off ((Submodule.span_singleton_le_iff_mem _ _).mpr h))
      ((perp_dim r.g.toFrame.right_ne).le.trans t)
  let : AddCommGroup (r.Γ z x.val.1) := Module.addCommMonoidToAddCommGroup ℂ
  let A := flatActs r z w x
  let B := (atCol u).comp A
  let E := (restrictY r.y).comp A
  have j : Function.Injective A := fun _ _ e => Subtype.ext (r.first_inj _ _ e)
  have u1 := r.first_bound A j (fun b => Radial.loses b.val.val.1)
  have u2 : rk E ≤ rk B := by
    apply rk_mono
    intro b bz
    have m : D ⊔ ray u ≤ LinearMap.ker (applyMat (A b)) := by
      rw [p.path.eq]
      exact sup_le (sup_le
        ((Submodule.span_singleton_le_iff_mem _ _).mpr (Radial.kill_z b.val.val.1))
        ((Submodule.span_singleton_le_iff_mem _ _).mpr b.property))
        ((Submodule.span_singleton_le_iff_mem _ _).mpr bz)
    rw [l] at m
    exact LinearMap.ext fun v => m v.property
  have u3 : LinearMap.range B ≤ ray a := by rintro _ ⟨b,rfl⟩; exact small b
  have u4 := u2.trans ((Submodule.finrank_mono u3).trans (dim_ray a))
  have tt := p.large_flat.trans (u1.trans (Nat.add_le_add_right u4 2))
  contradiction

theorem chain_plane (c : r.cut z y = r.cut t x)
    {a h : V} {N H : Mat4} (f : Respects r.F r.X (vecMulVec a h))
    (n : Respects r.F r.X N) (k : N *ᵥ z.val = -((vecMulVec a h) *ᵥ t.val))
    (u : H ∈ r.U)
    (g : send r.F (vecMulVec a h) (vecMulVec z.val x.val.1) = 0)
    (e : send r.F r.X H = send r.F N (vecMulVec z.val x.val.1) +
      send r.F (vecMulVec a h) (changeColumn (r := r) t z x.val.1 y.val.1)) :
    H ∈ columnsIn D := by
  intro v
  apply p.flat_test (a := a) (hitsY u v)
  intro b
  let L := r.firstOf z x.val.1 b.val
  let K := r.secondOf z x.val.1 b.val
  have l : L ∈ r.allowed z := b.val.val.1.property
  obtain ⟨J,G,_,_,_,j0⟩ := chain_lift p.ctx p.path.nz' p.nx p.cut c l
  have eq := chain_exchange f n ((r.allowed_iff _).mp l).2 e j0 g (r.word_eq _ _ b.val)
  change L *ᵥ H *ᵥ v ∈ ray a
  rw [mulVec_mulVec,eq,add_mulVec,← mulVec_mulVec,← mulVec_mulVec,outer_apply]
  have mz : N *ᵥ z.val ∈ ray a := by
    rw [k,outer_apply]
    exact (ray a).neg_mem ((ray a).smul_mem _ (in_ray _))
  exact (ray a).add_mem (ray_apply (r := r) (z := z) mz (p.flat_ray b.val b.property v))
    ((ray a).smul_mem _ (in_ray _))

end At
end Rank41.Cub

#print axioms Rank41.Cub.At.chain_plane
