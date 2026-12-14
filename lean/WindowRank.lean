import WindowRoute

/-! # A lower bound for the rank of the simultaneous observation map -/

noncomputable section
namespace Rank41.Radial
open Module Matrix Rank41.Incidence
variable {n : ℕ} (r : Radial n)

open Restriction Pencil


variable (h : Fin 4 → V)

def ports : r.Source →ₗ[ℂ] r.WindowChannel :=
  (r.port h).coprod
    (((LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight (scan r.window (h 0) (vecMulVec r.d r.y))).coprod
      ((LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight (scan r.window (h 0) (vecMulVec r.e r.y))))

theorem ports_value (w : r.activeSpace) (s t : ℂ) :
    r.ports h (w,s,t) = r.port h w + (s • scan r.window (h 0) (vecMulVec r.d r.y) +
      t • scan r.window (h 0) (vecMulVec r.e r.y)) := rfl

theorem ports_first (g : r.Covered) (p : r.RowChain h) (M : Mat4) :
    ∃ w : r.activeSpace, r.ports h (w,r.A M,r.N M) = scan r.window (h 0) M := by
  have off := g _ (r.adjust_A M) (r.adjust_N M)
  refine ⟨r.blockWord ⟨_,r.face_mem off⟩ 0,?_⟩
  rw [ports_value,r.port_scan g p off,adjust_eq,map_sub,map_sub,map_smul,map_smul]
  abel

theorem ports_restricted (g : r.Covered) (p : r.RowChain h)
    {M : Mat4} (m : Respects r.F r.X M) (i : Fin 4) :
    scan r.window (h i) M ∈ LinearMap.range (r.ports h) := by
  refine ⟨(r.blockWord ⟨_,r.face_mem m⟩ i,0,0),?_⟩
  rw [ports_value,zero_smul,zero_smul,zero_add,add_zero,r.port_scan g p m]

def portsGained : Submodule ℂ V where
  carrier := {u | ∀ M, scan r.window u M ∈ LinearMap.range (r.ports h)}
  zero_mem' := by
    intro M
    have e : scan r.window 0 M = 0 := by
      apply LinearMap.ext
      intro z
      funext i
      rw [scan_apply,mulVec_zero,dotProduct_zero]; rfl
    rw [e]
    exact Submodule.zero_mem _
  add_mem' {u v} j k := by
    intro M
    have e : scan r.window (u+v) M = scan r.window u M + scan r.window v M := by
      apply LinearMap.ext
      intro z
      funext i
      rw [LinearMap.add_apply,Pi.add_apply,scan_apply,scan_apply,scan_apply,mulVec_add,
        dotProduct_add]
    rw [e]
    exact Submodule.add_mem _ (j M) (k M)
  smul_mem' t u j := by
    intro M
    have e : scan r.window (t • u) M = t • scan r.window u M := by
      apply LinearMap.ext
      intro z
      funext i
      rw [LinearMap.smul_apply,Pi.smul_apply,scan_apply,scan_apply,mulVec_smul,dotProduct_smul]
    rw [e]
    exact Submodule.smul_mem _ _ (j M)

theorem ports_all (g : r.Strong) (p : r.RowChain h) : r.portsGained h = ⊤ := by
  have start : h 0 ∈ r.portsGained h := by
    intro M
    obtain ⟨w,e⟩ := r.ports_first h g.cov p M
    exact ⟨_,e⟩
  have go {u : V} (i : Fin 4) (e : (u,h i) ∈ r.E)
      (j : u ∈ r.portsGained h) : h i ∈ r.portsGained h := by
    intro M
    obtain ⟨s,t,d⟩ := g.row
    obtain ⟨b,hb⟩ := d.onto (r.A M,r.N M)
    have m : Respects r.F r.X (M - vecMulVec r.x b) :=
      g.cov _ (by rw [map_sub,show r.A (vecMulVec r.x b) = r.A M from congrArg Prod.fst hb,sub_self])
        (by rw [map_sub,show r.N (vecMulVec r.x b) = r.N M from congrArg Prod.snd hb,sub_self])
    have k := r.ports_restricted h g.cov p m i
    rw [map_sub,← r.scan_link e g.cov] at k
    exact (Submodule.sub_mem_iff_left _ (j (vecMulVec r.p b))).mp k
  have y := go 1 p.e0 start
  have z := go 2 p.e1 y
  exact p.whole _ start y z (go 3 p.e2 z)

theorem ports_rank (g : r.Strong) (p : r.RowChain h) :
    4 * finrank ℂ r.retained ≤ finrank ℂ (LinearMap.range (r.ports h)) := by
  have l (u M) : scan r.window u M ∈ LinearMap.range (r.ports h) :=
    (show u ∈ r.portsGained h from by rw [r.ports_all h g p]; trivial) M
  rw [retained,← screen_family_rank]
  exact Submodule.finrank_mono (screen_family_sub _ _ l)

end Rank41.Radial

#print axioms Rank41.Radial.ports_rank
