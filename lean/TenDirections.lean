import TenPencil

/-! # No fixed coefficient direction for the two linear equations -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r}


namespace Chart
variable (d : Chart t)

def mix (s : Two) : TestForm := s.1 • d.f + s.2 • d.j

theorem mix_active {s : Two} (n : s ≠ 0) : Audible t (d.mix s) := by
  have k : t.live ⊓ LinearMap.ker (d.f.prod d.j) = ⊥ := by
    apply bot_unique
    intro x h
    have e : (d.f x,d.j x) = (0,0) := h.2
    exact d.joint _ h.1 (congrArg Prod.fst e) (congrArg Prod.snd e)
  have l := balance t.live (d.f.prod d.j)
  rw [k,finrank_bot,add_zero,d.live] at l
  have top : t.live.map (d.f.prod d.j) = ⊤ := Submodule.eq_of_le_of_finrank_le le_top
    (by rw [finrank_top,l];exact dim_two.le)
  by_contra a
  have w (x : Two) : s.1 * x.1 + s.2 * x.2 = 0 := by
    obtain ⟨u,h,rfl⟩ := top.ge (show x ∈ (⊤ : Submodule ℂ Two) from Submodule.mem_top)
    exact Classical.byContradiction fun q => a ⟨u,h,q⟩
  exact n (Prod.ext (by simpa using w e₀) (by simpa using w e₁))

theorem on_line (s : Two) (a : V) (x : Datum 40) :
    d.code x (direction s a) = a ⬝ᵥ signal 40 (d.mix s) x := by
  have u : vector e₀ (d.code x) = signal 40 d.f x := congrArg Prod.fst (d.coordinates x)
  have v : vector e₁ (d.code x) = signal 40 d.j x := congrArg Prod.snd (d.coordinates x)
  change d.code x (lineForms (s.1 • a,s.2 • a)) = _
  rw [pair_at,u,v,smul_dotProduct,smul_dotProduct,signal_dot,signal_dot,signal_dot]
  rfl

theorem no_direction {s : Two} (n : s ≠ 0) (m : d.lines ≤ LinearMap.range (direction s)) :
    False := by
  let P := t.sliceSpace.map (signal 40 (d.mix s))
  have l : d.lines ≤ (ann P).map (direction s) := by
    intro w h
    obtain ⟨a,rfl⟩ := m h
    refine ⟨a,ann_iff.mpr ?_,rfl⟩
    rintro _ ⟨x,k,rfl⟩
    rw [← d.on_line]
    exact (Submodule.mem_dualCoannihilator _).mp h _ ⟨_,k,rfl⟩
  have i := (Submodule.finrank_mono l).trans (Submodule.finrank_map_le _ _)
  rw [d.dim_lines] at i
  have q := ann_dim P
  have a : 3 ≤ finrank ℂ P := d.large d.eligible (d.mix_active n)
  omega

end Chart

end Rank41.Ten

#print axioms Rank41.Ten.Chart.mix_active
#print axioms Rank41.Ten.Chart.no_direction
