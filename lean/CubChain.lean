import CubRecords

/-! # A chain of the column pencil gives an infinitesimal pair -/

noncomputable section
namespace Rank41.Cub
open Module Matrix Rank41.Incidence
open CoefficientRankSum RectangularCompletion Restriction Pencil
open scoped Classical

variable {r : Radial 40} {D : Submodule ℂ V} {z t w : perp r.y} {x y : r.E}

abbrev changeColumn (t z : perp r.y) (u v : V) := vecMulVec t.val u - vecMulVec z.val v

theorem chain_input (a : r.cut z y = r.cut t x) :
    send r.F r.X (changeColumn (r := r) t z x.val.2 y.val.2) =
      send r.F r.P (changeColumn (r := r) t z x.val.1 y.val.1) := by
  have c : (r.stripe t x - r.stripe z y) ∈ LinearMap.range r.placed := by
    apply (Submodule.Quotient.mk_eq_zero (LinearMap.range r.placed)).mp
    change (LinearMap.range r.placed).mkQ _ = 0
    rw [map_sub,sub_eq_zero]
    exact a.symm
  obtain ⟨B,hB⟩ := c
  let f := (dotLeft t.val).smulRight x - (dotLeft z.val).smulRight y
  have eq : r.pairedGrid B - f = 0 := by
    apply r.test_all
    · rw [LinearMap.sub_apply,r.grid_y]
      change 0 - ((t.val ⬝ᵥ r.y) • x - (z.val ⬝ᵥ r.y) • y) = 0
      rw [dotProduct_comm t.val,dotProduct_comm z.val,show r.y ⬝ᵥ z.val = 0 from z.property,
        show r.y ⬝ᵥ t.val = 0 from t.property,zero_smul,zero_smul,sub_zero,sub_zero]
    intro i
    rw [LinearMap.sub_apply,sub_eq_zero]
    exact congrFun hB i
  have e (b : V) :
      (vecMul b B.val,vecMul b (r.mate B)) =
        (vecMul b (changeColumn (r := r) t z x.val.1 y.val.1),
         vecMul b (changeColumn (r := r) t z x.val.2 y.val.2)) := by
    unfold changeColumn
    rw [vecMul_sub,vecMul_sub,vecMul_vecMulVec,vecMul_vecMulVec,vecMul_vecMulVec,
      vecMul_vecMulVec,dotProduct_comm b t.val,dotProduct_comm b z.val]
    have eb := LinearMap.congr_fun eq b
    rw [LinearMap.sub_apply,LinearMap.zero_apply,sub_eq_zero] at eb
    exact congrArg (fun u : r.E => u.val) eb
  have l : B.val = changeColumn (r := r) t z x.val.1 y.val.1 :=
    Matrix.vecMul_injective (funext fun b => congrArg Prod.fst (e b))
  have p : r.mate B = changeColumn (r := r) t z x.val.2 y.val.2 :=
    Matrix.vecMul_injective (funext fun b => congrArg Prod.snd (e b))
  rw [← l,← p,r.mate_eq]

theorem chain_zero {M N : Mat4} (mz : M *ᵥ z.val = 0) (nt : N *ᵥ z.val = -(M *ᵥ t.val))
    (u v : V) :
    N * vecMulVec z.val u + M * changeColumn (r := r) t z u v = 0 := by
  rw [changeColumn,Matrix.mul_sub,mul_vecMulVec,mul_vecMulVec,mul_vecMulVec,mz,nt,
    neg_vecMulVec,zero_vecMulVec,sub_zero,neg_add_cancel]

theorem chain_simult (c : r.cut z x = 0) (a : r.cut z y = r.cut t x)
    {M N : Mat4} (m : M ∈ r.allowed z) (n : Respects r.F r.X N)
    (nt : N *ᵥ z.val = -(M *ᵥ t.val)) :
    send r.F N (vecMulVec z.val x.val.1) + send r.F M (changeColumn (r := r) t z x.val.1 y.val.1)
      ∈ r.simult := by
  have mz := ((r.allowed_iff _).mp m).1
  have l := ((r.allowed_iff _).mp m).2
  constructor
  · apply (r.memS _).mpr
    rw [map_add,recover _ r.correct,recover _ r.correct]
    refine ⟨chain_zero (r := r) (z := z) (t := t) mz nt _ _,?_⟩
    intro i hi
    rw [Pi.add_apply,send_apply,send_apply,n _ (r.silent _ hi),l _ (r.silent _ hi),
      zero_mul,zero_mul,add_zero]
  change r.decode r.P (_ + _) = 0
  rw [map_add,r.exchange_pair (r.cut_zero c) _ n,r.exchange_pair (chain_input a) _ l]
  exact chain_zero (r := r) (z := z) (t := t) mz nt _ _

theorem chain_lift (h : Context r) (nz : z ≠ 0) (nx : x ≠ 0)
    (c : r.cut z x = 0) (a : r.cut z y = r.cut t x) {M : Mat4} (m : M ∈ r.allowed z) :
    ∃ N H : Mat4, Respects r.F r.X N ∧ N *ᵥ z.val = -(M *ᵥ t.val) ∧ H ∈ r.U ∧
      send r.F r.X H = send r.F N (vecMulVec z.val x.val.1) +
        send r.F M (changeColumn (r := r) t z x.val.1 y.val.1) := by
  obtain ⟨P⟩ := r.projection_exists h.dim
  obtain ⟨b,hb⟩ := normalized_dot (show z.val ≠ 0 from fun e => nz (Subtype.ext e))
  let N := r.surface b (-(M *ᵥ t.val))
  let B := vecMulVec z.val x.val.1
  let B' := changeColumn (r := r) t z x.val.1 y.val.1
  let W := send r.F N B + send r.F M B'
  have n : Respects r.F r.X N := r.surface_off h.rich.strong.cov _ _
  have nt : N *ᵥ z.val = -(M *ᵥ t.val) := by
    unfold N
    rw [r.surface_at,dotProduct_comm,hb,one_smul]
  have s : W ∈ r.simult := chain_simult c a m n nt
  obtain ⟨L,e⟩ := P.onto h.rich.reg (by decide) h.rich.strong.cov nz
    (r.first_ne nz nx c) (r.cut_zero c) (P.π W)
  have k : W - send r.F L.val B ∈ r.realWords := by
    apply (P.detects _ (r.simult.sub_mem s (r.feed_sim (r.cut_zero c) L))).mp
    rw [map_sub,sub_eq_zero]
    exact e.symm
  obtain ⟨H,u,d⟩ := k
  refine ⟨N-L.val,H,?_,?_,u,?_⟩
  · intro i hi
    rw [map_sub,n i hi,Radial.loses L i hi,sub_zero]
  · rw [sub_mulVec,nt,Radial.kill_z L,sub_zero]
  change send r.F r.X H = pack r.F B (N-L.val) + send r.F M B'
  rw [d,map_sub]
  change send r.F N B + send r.F M B' - send r.F L.val B =
    send r.F N B - send r.F L.val B + send r.F M B'
  abel

end Rank41.Cub

#print axioms Rank41.Cub.chain_input
#print axioms Rank41.Cub.chain_lift
