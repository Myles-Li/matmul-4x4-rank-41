import DoubleTwoSteps

/-! # A central pair gives two independent rows -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r}


namespace Chart
variable (d : Chart t)

theorem seed_pair {u v : r.pairSpace} (h : (u,v) ∈ d.corePairs)
    (n : (u,v) ≠ (0,0)) : u ≠ 0 ∧ v ∉ Submodule.span ℂ {u} := by
  constructor
  · intro z
    have nz : v ≠ 0 := fun k => n (Prod.ext z k)
    apply d.no_core_line (s := (0,1)) (by simp) nz
    change ((0:ℂ) • v,(1:ℂ) • v) ∈ d.corePairs
    rwa [zero_smul,one_smul,← z]
  intro k
  obtain ⟨b,q⟩ := Submodule.mem_span_singleton.mp k
  have nz : u ≠ 0 := by
    intro z
    exact n (Prod.ext z (by rw [← q,z,smul_zero]))
  apply d.no_core_line (s := (1,b)) (by simp) nz
  change ((1:ℂ) • u,b • u) ∈ d.corePairs
  rwa [one_smul,q]

theorem seed_support {a : V} {x : d.thirdMatch} (h : x.val ∈ centered d.thirdMatch r.y)
    (n : x ≠ 0) (l : x.val.1 a = 0) (k : x.val.2 a = 0) : a ∈ ray r.y := by
  obtain ⟨⟨u,v⟩,m,e⟩ := d.center_cover h
  have q : (place t u,place t v) = x.val := e
  have p : (u,v) ≠ (0,0) := fun z => n (Subtype.ext (e.symm.trans
    ((congrArg ((place t).prodMap (place t)) z).trans (map_zero _))))
  obtain ⟨b,f⟩ := d.seed_pair m p
  apply d.two_steps b f (d.core_comm m)
  · apply t.base_inj
    have j : place t u a = 0 := (LinearMap.congr_fun (congrArg Prod.fst q) a).trans l
    rw [map_zero,← t.field_b (t.A a u),← place_at,j]
    rfl
  apply t.base_inj
  have j : place t v a = 0 := (LinearMap.congr_fun (congrArg Prod.snd q) a).trans k
  rw [map_zero,← t.field_b (t.A a v),← place_at,j]
  rfl

end Chart

end Rank41.Ten

#print axioms Rank41.Ten.Chart.seed_pair
#print axioms Rank41.Ten.Chart.seed_support
