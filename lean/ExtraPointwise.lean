import ExtraOne

/-! # A generic plane with full quadratic rank and one multiplier -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter

variable {n : ℕ} {r : Radial n} {b : V} {B : r.pairSpace} {w : Words n}


structure Point (r : Radial n) (s : Split r) (b : V) : Prop where
  g : r.Covered
  ready : s.Ready
  nrm : r.Normal b
  free : FreeAt r b
  away : s.Away b
  dim : finrank ℂ (r.onPlane b) = 1
  span : Split.AllSquares r b
  pulse : s.K b ≠ 0 ∨ s.K = 0

namespace Split
variable {s : Split r}

theorem point_in (g : r.Covered) (no : ¬r.HasPair) (h : s.Ready)
    (more : finrank ℂ r.E < finrank ℂ r.pairSpace) (fa : ∃ b, FreeAt r b)
    {P : V → Prop} (p : General P) : ∃ b, P b ∧ Point r s b := by
  have v := joint_general p (joint_general (free_general fa) s.regular)
  obtain ⟨Q,q,t⟩ := normal_general r v
  obtain ⟨R,m,u⟩ := travels_general r q r.simult r.real_sub
  obtain ⟨b,hb,a⟩ := s.away g no more m
  obtain ⟨qb,travel⟩ := u _ hb
  obtain ⟨⟨pb,f,reg⟩,nrm⟩ := t _ qb
  have sq := s.independent g h f reg a nrm travel more
  exact ⟨b,pb,g,h,nrm,f,a,s.first_one g h nrm more sq,sq,reg⟩

end Split

namespace Point
variable {s : Split r} (p : Point r s b)

include p

theorem local_zero (m : B ∈ r.onPlane b) (nb : B ≠ 0) :
    localRelations (reads r b) (rightWord r B) = ⊥ := by
  have eq : line B = r.onPlane b :=
    Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr m)
      (p.dim.le.trans (finrank_span_singleton nb).ge)
  apply bot_unique
  intro Q e
  rw [Submodule.mem_bot]
  apply p.span Q e.1
  intro W hw i hi
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp (eq.ge hw)
  apply e.2 i
  intro h
  exact hi (by rw [Submodule.coe_smul,map_smul,show r.F.right i B.val = 0 from h,smul_zero])

theorem faithful (m : B ∈ r.onPlane b) (nb : B ≠ 0) :
    Function.Injective (s.H b B) :=
  s.single p.away p.g p.nrm.1 m nb p.dim

end Point

end Rank41.Extra

#print axioms Rank41.Extra.Split.point_in
#print axioms Rank41.Extra.Point.local_zero
#print axioms Rank41.Extra.Point.faithful
