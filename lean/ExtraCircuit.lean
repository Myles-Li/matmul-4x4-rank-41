import ExtraPinned

/-! # The exceptional labels carry exactly one output relation -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter

variable {n : ℕ} {r : Radial n} {b : V} {B : r.pairSpace} {w : Words n}


namespace Split
variable (s : Split r)

structure Circuit : Prop where
  off : ∀ w ∈ r.realWords, w ∈ within s.k → w = 0
  eigen : r.scale r.P s.k ∈ line s.k

theorem circuit (g : r.Strong) (f : r.BroadColumns) (no : ¬ r.HasPair)
    (h : s.Ready) (more : finrank ℂ r.E < finrank ℂ r.pairSpace)
    (fa : ∃ b, FreeAt r b) (j : rankChoice r.F r.y) : s.Circuit := by
  have fg : General (Four r) := r.four_general g f
  obtain ⟨Q,q,e⟩ := s.fix_general (joint_general fg (general_peak j))
  obtain ⟨b,hb,p⟩ := point_in g.cov no h more fa q
  obtain ⟨⟨four,peak⟩,fix⟩ := e _ hb
  obtain ⟨B,m,nb⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := r.slice b) more)
  obtain ⟨off,pin⟩ := p.difference peak four fix m nb
  refine ⟨off,?_⟩
  have z := pin _ (s.radial_zero 0 1)
  rw [panel_apply] at z
  simpa [Extn.radial] using z

theorem nonzero : s.k ≠ 0 := by
  intro e
  have a := s.one
  rw [e,map_zero] at a
  exact zero_ne_one a

theorem supported : s.k ∈ within s.k := fun _ hi => not_ne_iff.mp hi

theorem scaled (M : Mat4) : r.scale M s.k ∈ within s.k := by
  intro i hi
  rw [scale_apply,s.supported i hi,mul_zero]

variable {s}

theorem Circuit.unique (c : s.Circuit) (hw : w ∈ within s.k) (z : out r.F w = 0) :
    w ∈ line s.k := by
  obtain ⟨a,e⟩ := Submodule.mem_span_singleton.mp c.eigen
  have hit : r.scale r.P w = a • w := by
    funext i
    rw [scale_apply,Pi.smul_apply,smul_eq_mul]
    by_cases hi : s.k i = 0
    · rw [hw i (not_ne_iff.mpr hi),mul_zero,mul_zero]
    have j := congrFun e i
    rw [scale_apply,Pi.smul_apply,smul_eq_mul] at j
    rw [mul_right_cancel₀ hi j]
  have m : w ∈ r.simult := by
    refine ⟨(r.memS _).mpr ⟨z,fun i hi => hw i ?_⟩,?_⟩
    · exact not_ne_iff.mpr (((r.memS _).mp s.mem.1).2 i hi)
    change out r.F (r.scale r.P w) = 0
    rw [hit,map_smul,z,smul_zero]
  have a := c.off _ (s.rem _ m)
    ((within s.k).sub_mem hw ((within s.k).smul_mem _ s.supported))
  exact Submodule.mem_span_singleton.mpr ⟨_,(sub_eq_zero.mp a).symm⟩

theorem Circuit.kernel (c : s.Circuit) (x : T) :
    r.scale (r.panel b x) s.k ∈ line s.k ↔ s.K b x.1 = 0 := by
  have z : out r.F (r.scale (r.panel b x) s.k) = s.K b x.1 := r.read_panel s.mem b x
  constructor
  · intro h
    obtain ⟨a,e⟩ := Submodule.mem_span_singleton.mp h
    rw [← z,← e,map_smul,((r.memS _).mp s.mem.1).1,smul_zero]
  exact fun h => c.unique (s.scaled _) (z.trans h)

end Split

end Rank41.Extra

#print axioms Rank41.Extra.Split.circuit
#print axioms Rank41.Extra.Split.Circuit.unique
#print axioms Rank41.Extra.Split.Circuit.kernel
