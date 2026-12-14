import ExtraMove

/-! # Extending the two radial equations to a hyperplane -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter

variable {n : ℕ} {r : Radial n} {b : V} {B : r.pairSpace} {w : Words n}


namespace Split

variable {s : Split r} {u : Words n}

abbrev packet (s : Split r) (b : V) := r.thin b ⊔ line s.k

def Admits (s : Split r) (b : V) (u : Words n) :=
  ∀ x : T, x.1 = 0 → panelMap r b u x ∈ s.packet b

theorem admit_energy (g : r.Covered) (q : w ∈ s.packet b)
    {x : T} (z : s.K b x.1 = 0) : energy r b w x = 0 := by
  obtain ⟨v,hv,_,m,rfl⟩ := Submodule.mem_sup.mp q
  obtain ⟨d,rfl⟩ := Submodule.mem_span_singleton.mp m
  rw [map_add,map_smul,energy_thin g hv,zero_add,LinearMap.smul_apply,energy_eq _ s.mem]
  change d • s.K b x.1 = 0
  rw [z,smul_zero]

theorem Admits.inside (a : s.Admits b u) (g : r.Covered)
    {x : T} (z : s.K b x.1 = 0) : panelMap r b u x ∈ r.simult := by
  apply active_simult (diag_active g b u x) (b := b)
  intro y hy
  exact (pulse_swap r b u x y).trans (admit_energy g (a y hy) z)

theorem Admits.lift (a : s.Admits b u) (g : r.Covered)
    {x : T} (z : s.K b x.1 = 0) {y : T} (zy : s.K b y.1 = 0) :
    energy r b (panelMap r b u x) y =
      vecMulVec y.1 (vecMul b (s.body (panelMap r b u x))) := by
  have k := a.inside g z
  rw [energy_eq _ k,field_apply,s.act g k,zy,smul_zero,add_zero]

theorem Admits.high (a : s.Admits b u) (g : r.Covered) (l : Extn.Form)
    (silent : ∀ t : T, l t = 0 → s.K b t.1 = 0) {x : T} (hx : l x = 0) :
    panelMap r b u x ∈ s.packet b := by
  have k := a.inside g (silent _ hx)
  obtain ⟨m,e⟩ := s.decomp k
  have h : vecMul b (s.body (panelMap r b u x)) = 0 := by
    by_contra n
    have bound : finrank ℂ (LinearMap.ker l) ≤ 3 := by
      apply small_tail _ (a := x.1)
      intro y hy
      apply column_ray (v := vecMul b (s.body (panelMap r b u y))) _ n
      rw [← a.lift g (silent _ hx) (silent _ hy),← a.lift g (silent _ hy) (silent _ hx)]
      exact pulse_swap r b u _ _
    have d := l.finrank_range_add_finrank_ker
    have v := (LinearMap.range l).finrank_le
    rw [finrank_self] at v
    rw [dimT] at d
    omega
  apply Submodule.mem_sup.mpr
  refine ⟨_,⟨⟨_,m,rfl⟩,?_⟩,_,Submodule.mem_span_singleton.mpr ⟨_,rfl⟩,e⟩
  change vecMul b (r.splitWord (send r.F r.X _)) = 0
  rw [r.splitWord_eq,h]

end Split

end Rank41.Extra

#print axioms Rank41.Extra.Split.Admits.high
