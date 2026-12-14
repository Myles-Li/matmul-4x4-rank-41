import TightEdges

/-! # Passing row conditions to individual active outputs -/

noncomputable section
namespace Rank41.Radial
open Module Matrix Rank41.Incidence
variable {n : ℕ} (r : Radial n)


open Pencil

theorem lift_full (cov : r.Covered) (full : r.H = ⊤) (P : Mat4 → Mat4 → Prop)
    (add : ∀ M N U V, P M N → P U V → P (M + U) (N + V))
    (row : ∀ a u v : V, (u,v) ∈ r.E → P (vecMulVec a u) (vecMulVec a v))
    (ker : ∀ M ∈ r.J, P 0 M) (w : Word ℂ (Fin n)) (off : ∀ k ∈ r.I, w k = 0) :
    P (out r.F w) (r.decode r.P w) := by
  have lifts (M : Mat4) : ∃ t, (∀ k ∈ r.I, t k = 0) ∧ out r.F t = M ∧ P M (r.decode r.P t) := by
    induction M using Matrix.induction_on with
    | h_add M N mh nh =>
      obtain ⟨t,ti,to',mt⟩ := mh
      obtain ⟨s,si,so',ns⟩ := nh
      exact ⟨t+s,fun k hk => by simp [ti k hk,si k hk],by rw [map_add,to',so'],
        by rw [map_add]; exact add _ _ _ _ mt ns⟩
    | h_std_basis i j c =>
      let a : V := c • Pi.single i 1
      let u : V := Pi.single j 1
      have eq : vecMulVec a u = Matrix.single i j c := by
        unfold a u
        rw [smul_vecMulVec,unit_outer,Matrix.smul_single,smul_eq_mul,mul_one]
      obtain ⟨v,e⟩ := (r.H_mem u).mp (by rw [full]; exact Submodule.mem_top)
      obtain ⟨t,ti,to',td⟩ := e a (Or.inr cov)
      exact ⟨t,ti,to'.trans eq,by rw [← eq,td]; exact row a u v e⟩
  obtain ⟨t,ti,to',pt⟩ := lifts (out r.F w)
  have m : w-t ∈ r.S := (r.memS _).mpr
    ⟨by rw [map_sub,to',sub_self],fun k hk => by simp [ti k hk,off k hk]⟩
  have v := ker _ ((r.J_mem _).mpr ⟨_,m,rfl⟩)
  simpa only [add_zero,map_sub,add_sub_cancel] using add _ _ _ _ pt v

theorem lift_rows (h : r.Tight) (P : Mat4 → Mat4 → Prop)
    (add : ∀ M N U V, P M N → P U V → P (M + U) (N + V))
    (row : ∀ a u v : V, (u,v) ∈ r.E → P (vecMulVec a u) (vecMulVec a v))
    (ker : ∀ M ∈ r.J, P 0 M) (w : Word ℂ (Fin n)) (off : ∀ k ∈ r.I, w k = 0) :
    P (out r.F w) (r.decode r.P w) :=
  r.lift_full h.cov h.full P add row ker w off

theorem probe_pair (h : r.Tight) (w : Word ℂ (Fin n)) (off : ∀ k ∈ r.I, w k = 0) :
    (probe r.obs (out r.F w),probe r.obs (r.decode r.P w)) ∈ r.E := by
  apply r.lift_rows h (fun M N => (probe r.obs M,probe r.obs N) ∈ r.E) _ _ _ w off
  · intro M N U V a b
    rw [map_add,map_add]
    exact r.E.add_mem a b
  · intro a u v e
    rw [probe_outer,probe_outer]
    exact r.E.smul_mem _ e
  · intro M m
    rw [map_zero]
    exact (r.W_obs h m).1

theorem read_test (h : r.Tight) {c : ℂ} {z : V} (a : r.Annihilates c z)
    (w : Word ℂ (Fin n)) (off : ∀ k ∈ r.I, w k = 0) :
    (r.decode r.P w - c • out r.F w) *ᵥ z ∈ ray (r.theta c) := by
  apply r.lift_rows h (fun M N => (N - c • M) *ᵥ z ∈ ray (r.theta c)) _ _ _ w off
  · intro M N U V b d
    rw [smul_add,add_sub_add_comm,add_mulVec]
    exact Submodule.add_mem _ b d
  · intro t u v e
    rw [sub_mulVec,smul_mulVec,outer_apply,outer_apply,r.edge_ann a e,
      smul_smul,sub_self]
    exact Submodule.zero_mem _
  · intro M m
    rw [smul_zero,sub_zero]
    exact r.J_test h a m

end Rank41.Radial

#print axioms Rank41.Radial.probe_pair
#print axioms Rank41.Radial.read_test
