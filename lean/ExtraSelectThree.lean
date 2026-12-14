import ExtraInnerThree

/-! # Keeping three constrained directions independent on a general plane -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter

open Poles
variable {r : Radial 40} {s : Split r} {b : V} {B : r.pairSpace} {J : Finset (Fin 40)}


namespace Face
variable (p : Face s)

def Three (b : V) :=
  finrank ℂ (r.onPlane b) = 1 ∧ ∃ B ∈ r.onPlane b, B ≠ 0 ∧ ∃ η, 3 ≤ rk (p.projectCore b B η)

theorem rescale (c : ℂ) (n : c ≠ 0) (u : V) :
    rk (p.projectCore b (c • B) u) = rk (p.projectCore b B u) := by
  have e (x : p.core b) : p.projectCore b (c • B) u x = c • p.projectCore b B u x := by
    change vecMul u (s.body (send r.F (r.panel b x.val) (c • B.val))) =
      c • vecMul u (s.body (send r.F (r.panel b x.val) B.val))
    rw [map_smul,map_smul,vecMul_smul]
  exact le_antisymm (rk_mono fun x h => (e x).trans (by rw [h,smul_zero]))
    (rk_mono fun x h => (smul_eq_zero.mp ((e x).symm.trans h)).resolve_left n)

theorem invariant (d : finrank ℂ (r.onPlane b) = 1) (m : B ∈ r.onPlane b) (z : B ≠ 0)
    {C : r.pairSpace} (l : C ∈ r.onPlane b) (v : C ≠ 0) (u : V) :
    rk (p.projectCore b B u) = rk (p.projectCore b C u) := by
  have e : Extn.line B = r.onPlane b :=
    Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr m)
      (d.le.trans (finrank_span_singleton z).ge)
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp (e.ge l)
  exact (p.rescale c (fun a => v (by rw [a,zero_smul])) u).symm

theorem independent_three {η : V} (h : 3 ≤ rk (p.projectCore b B η)) :
    ∃ (ι : Type) (_ : Fintype ι) (k : ι → Fin 4), 3 ≤ Fintype.card ι ∧
      LinearIndependent ℂ (fun i => vecMul η (p.inner b B (k i))) := by
  let A := fun i => vecMul η (p.inner b B i)
  obtain ⟨ι,k,hk,e,w⟩ := exists_linearIndependent' ℂ A
  let _ := Fintype.ofInjective k hk
  refine ⟨ι,inferInstance,k,?_,w⟩
  rw [← finrank_span_eq_card w,e]
  rwa [rk,p.core_range] at h

theorem three_of_ind {η : V} {ι : Type} [Fintype ι] {k : ι → Fin 4}
    (n : 3 ≤ Fintype.card ι)
    (h : LinearIndependent ℂ (fun i => vecMul η (p.inner b B (k i)))) :
    3 ≤ rk (p.projectCore b B η) := by
  rw [rk,p.core_range]
  rw [← finrank_span_eq_card h] at n
  exact n.trans (Submodule.finrank_mono (Submodule.span_mono
    (by rintro _ ⟨i,rfl⟩; exact ⟨k i,rfl⟩)))

theorem open_three (q : Trial r s) (w : ∃ b, p.Three b) : General p.Three := by
  classical
  refine ⟨w,?_⟩
  rintro b ⟨e,B,m,n,η,h⟩ a
  obtain ⟨u,d,v,z,nv,t,l,g⟩ := pencil_curve q a b
  rw [p.invariant e m n l nv η] at h
  obtain ⟨ι,fi,k,nk,hk⟩ := p.independent_three h
  let A := fun c : ℂ => fun i => vecMul η (p.inner (a+c • b) (u c) (k i))
  let y := fun i => vecMul η (p.inner b v (k i))
  let δ := fun i => d + depth (k i)
  have R (i) : Runs (fun c => A c i) (δ i) (y i) :=
    (p.inner_run q.g.cov a b z (k i)).map (atRow η)
  obtain ⟨c,xc⟩ := leading_free (p := A) R hk
  have j := (neg_injective (G := ℂ)).tendsto_cofinite.eventually
    (regular_independence (p := A) R xc)
  filter_upwards [simple_kernel q e a,j] with x hx ix
  rw [sub_eq_add_neg,← neg_smul] at hx ⊢
  exact ⟨hx,u (-x),g _,t _,η,p.three_of_ind (k := k) nk ix⟩

end Face

end Rank41.Extra

#print axioms Rank41.Extra.Face.open_three
