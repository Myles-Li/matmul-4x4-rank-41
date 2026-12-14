import ExtraCompare

/-! # Passing a uniform right restriction to the first panel -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter

open Poles
variable {r : Radial 40} {s : Split r} {b : V} {B : r.pairSpace} {J : Finset (Fin 40)}


open Minor

theorem whole_case (a : Trial r s) (live : Disjoint r.I J) (off : Disjoint s.block J)
    {d : ℕ} (count : FitSize J.card d) (low : rk (whole r.F J) ≤ d) (x : V) :
    rk (incident r J x) ≤ d := by
  obtain ⟨b,z,B,p,m,nb,_,_,high⟩ := a.choose J x
  have e : d ≤ 4 := by rcases count with h|h <;> omega
  exact high.trans (compare_rank count p m nb a.two live off (low.trans e)
    low (reach_all _) (fun t => ⟨_,rfl⟩))

theorem row_case (a : Trial r s) (live : Disjoint r.I J) (off : Disjoint s.block J)
    {d : ℕ} (count : FitSize J.card d) {v : V} (nv : v ≠ 0)
    (k : ∀ i ∈ J, ∀ x, axisMap r.F i x ∈ ray v) (x : V) :
    rk (incident r J x) ≤ d := by
  obtain ⟨b,z,B,p,m,nb,sharp,hz,high⟩ := a.choose J x
  have along (i : ↥J) : Along (r.F.right i) v := by
    intro u t ht
    rw [axis_value]
    obtain ⟨l,e⟩ := Submodule.mem_span_singleton.mp (k _ i.property u)
    rw [← e,dotProduct_smul,dotProduct_comm,ht,smul_zero]
  choose f e using fun i => (along i).factor nv
  let L := LinearMap.pi f
  have sm : rk (whole r.F J) ≤ 4 := by
    apply le_trans _ ((LinearMap.range (atCol v)).finrank_le.trans dimV.le)
    apply rk_mono
    intro M h
    funext i
    change r.F.right i M = 0
    rw [e i,show M *ᵥ v = 0 from h,map_zero]
  let W := (domain r.y b).map L
  have dim : finrank ℂ W ≤ d := (Submodule.finrank_map_le L _).trans
    (domain_dim (r := r) r.g.toFrame.right_ne p.nrm.1).le |>.trans (by rcases count with h|h <;> omega)
  have reach : reaches J W := by
    intro i
    refine ⟨L z,⟨_,hz,rfl⟩,?_⟩
    intro zero
    apply never_zero r i
    apply sharp.sees
    intro w
    rw [e i,outer_apply,map_smul,show f i z = 0 from zero,smul_zero]
  apply high.trans (compare_rank count
    p m nb a.two live off sm dim reach ?_)
  intro t
  let M := s.H b B t
  refine ⟨M *ᵥ v,?_,funext fun i => (e i M).symm⟩
  obtain ⟨y,k⟩ := s.H_row p.g a.ready m t
  exact ⟨by change r.y ⬝ᵥ (s.H b B t *ᵥ v) = 0; rw [dotProduct_mulVec,y,zero_dotProduct],
    by change b ⬝ᵥ (s.H b B t *ᵥ v) = 0; rw [dotProduct_mulVec,k,zero_dotProduct]⟩

end Rank41.Extra

#print axioms Rank41.Extra.whole_case
#print axioms Rank41.Extra.row_case
