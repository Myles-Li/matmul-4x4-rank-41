import ExtraFace

/-! # The controlling row sees the radial anchor and the moving column -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter

open Poles
variable {r : Radial 40} {s : Split r} {b : V} {B : r.pairSpace} {J : Finset (Fin 40)}


namespace Face
variable (p : Face s)

theorem hit (t : Trial r s) (e : Eligible (entries r.A) (entries r.N)) :
    p.c ⬝ᵥ r.x ≠ 0 := by
  intro z
  have h := p.controls t e (M := r.X) r.g.ax r.g.nx
    (by rw [X,vecMul_vecMulVec,z,zero_smul])
  obtain ⟨i,hi⟩ : ∃ i, s.k i ≠ 0 := by by_contra! a; exact s.nonzero (funext a)
  have m : i ∈ s.block := (s.in_block i).mpr hi
  exact r.active_nonzero _ (Finset.disjoint_right.mp s.active_block m)
    (congrFun (LinearMap.mem_ker.mp h) ⟨i,Finset.mem_union_right _ m⟩)

theorem trace_zero (t : Trial r s) (e : Eligible (entries r.A) (entries r.N)) {x : T}
    (h : vecMul p.c (r.panel b x) = 0) : s.traceOn b x = 0 := by
  have l := p.controls t e (panel_cut x).1 (panel_cut x).2 h
  rw [s.trace_eq]
  funext i
  rw [scale_apply,Pi.zero_apply]
  by_cases k : i ∈ s.block
  · rw [show r.F.left i (r.panel b x) = 0 from congrFun (LinearMap.mem_ker.mp l)
      ⟨i,Finset.mem_union_right _ k⟩,zero_div,zero_mul]
  rw [not_ne_iff.mp (mt (s.in_block _).mpr k),mul_zero]

theorem pulse (t : Trial r s) (f : FreeRow r.y b) (u : V) (a : p.c ⬝ᵥ u = 1) :
    s.K b u ≠ 0 := by
  intro k
  let x : T := (u,0,0)
  obtain ⟨c,m⟩ := Submodule.mem_span_singleton.mp
    ((t.circuit.kernel (b := b) x).mpr k)
  let y : T := x - c • slot 4
  have z : y ∈ LinearMap.ker (s.traceOn b) := by
    have l : s.traceOn b (slot 4) = s.k := by
      rw [s.trace_eq,panel_four]
      funext i
      rw [scale_apply]
      by_cases n : i ∈ r.I
      · rw [((r.memS _).mp s.mem.1).2 _ n,mul_zero]
      rw [div_self (r.active_nonzero i n),one_mul]
    rw [LinearMap.mem_ker,show y = x - c • slot 4 from rfl,map_sub,map_smul,l,s.trace_eq,m,sub_self]
  have l : r.panel b y ∈ untouched r s.rest :=
    LinearMap.mem_ker.mpr (funext fun i => s.vanish t.g.cov z i i.property)
  have h := p.row_zero l
  obtain ⟨v,hv,nv⟩ := f
  have d : y.1 = u := by
    change u - c • head (slot 4) = u
    rw [low_slot _ (by decide),smul_zero,sub_zero]
  rw [rim_eq,d,vecMul_add,vecMul_vecMulVec,vecMul_vecMulVec,a,one_smul] at h
  apply nv
  have e := congrArg (fun w : V => w ⬝ᵥ v) h
  simpa only [add_dotProduct,smul_dotProduct,hv,smul_zero,zero_add,zero_dotProduct] using e

end Face

end Rank41.Extra

#print axioms Rank41.Extra.Face.pulse
#print axioms Rank41.Extra.Face.hit
#print axioms Rank41.Extra.Face.trace_zero
