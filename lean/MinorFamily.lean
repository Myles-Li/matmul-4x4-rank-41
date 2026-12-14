import MinorOne
import MinorMotion

/-! # A physical section would give a polynomial family of degree at least three -/

noncomputable section
namespace Rank41.Minor
open Module Matrix Rank41.Incidence

open Radial Motion Filter


open Poles Extn Pencil Restriction
variable {r : Radial 40}

def Physical (r : Radial 40) := ∀ b, ∃ u ∈ r.onPlane b, u ≠ 0 ∧ r.family b u = 0

theorem mobile_one {a b z : V} (g : r.Covered) (sm : finrank ℂ r.simult ≤ 13)
    (l : Line r a b z) (ph : Physical r) :
    finrank ℂ (LinearMap.ker (action r b)) = 1 := by
  rw [in_kernel]
  obtain ⟨v,k,nv,d⟩ := ph b
  have j := Submodule.finrank_mono ((Submodule.span_singleton_le_iff_mem _ _).mpr k)
  rw [finrank_span_singleton nv] at j
  by_contra bad
  exact r.no_physical g (by omega) ⟨l.free,l.mobile,entire_inj l.ent l.free⟩ (by omega) k nv d

theorem family {ι : Type} [Finite ι] (g : r.Covered)
    (sm : finrank ℂ r.simult ≤ 13) (p : ¬r.HasPair)
    (large : finrank ℂ (actual r) < finrank ℂ r.pairSpace)
    (h : initial r.F r.y) (W : ι → Submodule ℂ V) (ok : ∀ i, ¬perp r.y ≤ W i)
    (o : Outside (Minor.walls r.F) r.y) (ph : Physical r) :
    ∃ f : Family r, ∀ i, f.z ∉ W i := by
  let : AddCommGroup (actual r) := Module.addCommMonoidToAddCommGroup ℂ
  obtain ⟨b,Q,hQ,high⟩ := choose_line g p h W ok
  obtain ⟨a₀,ha₀⟩ := hQ.1
  obtain ⟨z₀,l₀,_⟩ := high a₀ ha₀
  have db := mobile_one g sm l₀ ph
  have both (c) : ∃ u, u ≠ 0 ∧ action r c u = 0 ∧ r.family c u = 0 := by
    obtain ⟨u,hu,nu,ku⟩ := ph c
    exact ⟨u,nu,Subtype.ext (LinearMap.mem_ker.mp hu),ku⟩
  obtain ⟨a,u,d,v,ha,w,nv,bv,bf,nu,e,ef,shift⟩ :=
    anchored (action r) r.family large b db both hQ
  obtain ⟨z,l,avo⟩ := high a ha
  have k : v ∈ r.onPlane b := LinearMap.mem_ker.mpr (congrArg Subtype.val bv)
  have e' (t) : u t ∈ r.onPlane (a+t • b) :=
    LinearMap.mem_ker.mpr (congrArg Subtype.val (e t))
  have m : Contact r b v := ⟨g,by omega,bf,l.free,k,nv,entire_inj l.ent l.free _ k nv⟩
  have zf (t : ℂ) : Contact r (a+t • b) (u t) :=
    ⟨g,by omega,ef t,l.free_at t,e' t,nu t,entire_inj (l.move t) (l.free_at t) _ (e' t) (nu t)⟩
  have ind (t) := always (zf t) (shift t)
  have dk (t : ℂ) : finrank ℂ (LinearMap.ker (action r a + t • action r b)) = 1 := by
    rw [← map_smul,← map_add,in_kernel]
    exact at_most_one (zf t) sm (ind t) o l.sharp l.nz ⟨l.yz,l.zero_at t⟩ (l.move t)
  have span := kernel_span (A := action r a) large w nv bv nu
    (fun t => by rw [← map_smul,← map_add,e]) db dk
  have j := scores_bound w
  rw [span,finrank_top] at j
  have four := actual_bound p large
  exact ⟨⟨a,b,z,u,v,d,l,w,by omega,zf,m,ind⟩,avo⟩

end Rank41.Minor

#print axioms Rank41.Minor.family
