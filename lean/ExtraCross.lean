import ExtraPartition

/-! # The skew derivative vanishes outside the two exceptional groups -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter

open Poles
variable {r : Radial 40} {s : Split r} {b : V} {B : r.pairSpace} {J : Finset (Fin 40)}


open Minor

theorem mixed {Q : Extn.Quad} (q : Extn.Sym Q) (l f : Extn.Form) {a d : ℂ}
    (z : l (Q l) = 0) : contract Q (fun x y => l x * (a * l y + d * f y)) =
    contract Q (fun x y => f x * (d * l y)) := by
  have h : (fun x y => l x * (a * l y + d * f y)) =
      (fun x y => l x * (a • l + d • f) y) := rfl
  have h' : (fun x y => f x * (d * l y)) = (fun x y => f x * (d • l) y) := rfl
  rw [h,h',contract_mul,contract_mul,LinearMap.add_apply,LinearMap.smul_apply,
    LinearMap.smul_apply,z,smul_zero,zero_add,q,LinearMap.smul_apply]

theorem bare_zero (two : r.I.card = 2) {Q : Extn.Quad} (q : Q ∈ outsideQuads s b)
    {i : Fin 40} (m : i ≠ r.i) (n : i ≠ r.j) (v : i ∉ s.block) :
    reads r b i (Q (reads r b i)) = 0 := by
  have k : i ∉ r.I := by
    rw [← Finset.eq_of_subset_of_card_le r.ij_subset (r.ij_size.symm ▸ two.le)]
    simp [m,n]
  have e : i ∈ s.restᶜ := Finset.mem_compl.mpr (fun h => (Finset.mem_union.mp h).elim k v)
  have p : sumQuad (sample r b) Q i = 0 := congrFun (LinearMap.mem_ker.mp q.2) ⟨i,e⟩
  have y : sample r b i = (r.F.left i r.X)⁻¹ • reads r b i := rfl
  have c := inv_ne_zero (r.active_nonzero _ k)
  rw [sumQuad_apply,y,LinearMap.smul_apply,map_smul,map_smul] at p
  exact (smul_eq_zero.mp ((smul_eq_zero.mp p).resolve_left c)).resolve_left c

def crossTerm (r : Radial 40) (b u v : V) (D H : T →ₗ[ℂ] Mat4) (x y : T) :=
  send r.F (r.panel b x) (D y) - send r.F (liftPair r b u v x) (H y)

theorem Stage.off_zero (p : Stage s b B) (two : r.I.card = 2) {Q : Extn.Quad}
    (q : Q ∈ outsideQuads s b) {D : T →ₗ[ℂ] Mat4} {w : Words 40} {u v : V}
    (a : ∀ i : outside (place r s.block J), ∀ x, r.F.right i (D x) =
      w i * r.F.left i (r.panel b x) + unrestricted r B i * r.F.left i (liftPair r b u v x))
    {i} (hi : i ∉ s.block) :
    contract Q (crossTerm r b u v D (s.H b B)) i = 0 := by
  unfold contract
  rw [Finset.sum_apply]
  simp only [crossTerm,Pi.sub_apply,send_apply,Finset.sum_sub_distrib]
  by_cases m : i = r.i
  · subst i
    simp only [show r.F.left r.i = r.A from rfl,(panel_cut _).1,(lift_cut _ _ _).1,
      zero_mul,Finset.sum_const_zero,sub_zero]
  by_cases n : i = r.j
  · subst i
    simp only [show r.F.left r.j = r.N from rfl,(panel_cut _).2,(lift_cut _ _ _).2,
      zero_mul,Finset.sum_const_zero,sub_zero]
  let j : outside (place r s.block J) := ⟨i,m,n,hi⟩
  apply sub_eq_zero.mpr
  have e (x) : r.F.right i (D x) = _ := a j x
  have h (x) : r.F.right i (s.H b B x) = _ := p.regular two J j x
  simp_rw [e,h]
  exact mixed (blends_sym ⊤ (in_panel Q q.1)) (reads r b i)
    ((r.F.left i).comp (liftPair r b u v)) (a := w i) (d := unrestricted r B i)
    (bare_zero two q m n hi)

end Rank41.Extra

#print axioms Rank41.Extra.Stage.off_zero
