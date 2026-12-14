import ExtraSaveOne

/-! # The residual cases after saving one degree -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter

open Poles
variable {r : Radial 40} {s : Split r} {b : V} {B : r.pairSpace} {J : Finset (Fin 40)}


namespace Arc
variable (f : Arc s)

theorem one_less (full : Function.Surjective (s.Z f.v))
    (e : Eligible (entries r.A) (entries r.N)) (k : J ∈ f.due) : f.Pays J (f.d-1) := by
  obtain ⟨p,t,h⟩ := f.due_iff.mp k
  obtain ⟨i,n,x⟩ := f.label h full
  obtain ⟨j,m,C,a,y⟩ := f.cross_label p n x e
  have z (c : ℂ) : (fun u => f.component j u - c * f.component i u) ≠ 0 := by
    intro eq
    let L : r.pairSpace →ₗ[ℂ] ℂ :=
      (LinearMap.proj j).comp (word r) - c • (LinearMap.proj i).comp (word r)
    have l : scores f.u ≤ LinearMap.ker L :=
      Submodule.span_le.mpr (by rintro _ ⟨u,rfl⟩; exact LinearMap.mem_ker.mpr (congrFun eq u))
    have q : word r C j - c * word r C i = 0 := l (f.span.ge Submodule.mem_top)
    rw [a,mul_zero,sub_zero] at q
    exact y q
  have run (i) : Runs (f.component i) (f.d-1+1) (word r f.v i) := by
    rw [show f.d-1+1 = f.d by have := f.degree; omega]
    exact f.component_runs i
  obtain ⟨g,b,d,v,l⟩ := save_one (run j) (run i) x z
  refine ⟨p,g,b,d,v,fun t => ?_⟩
  rcases l t with w|w
  · exact ⟨_,m,w⟩
  exact ⟨_,n,w⟩

theorem sharp_bill (fp : Outside (flatWall r.F) r.y) (fq : Outside (fillWall r.F) r.y)
    (peak : Peak r f.b) (e : Eligible (entries r.A) (entries r.N))
    {x : ℕ} (basis : BasisCost f x) :
    finrank ℂ s.Result * f.d ≤ f.d - 1 + x ∨
      finrank ℂ s.Result * f.d ≤ 9 * (f.d-3) + x := by
  have full := f.full fp fq peak
  by_cases small : f.due.card ≤ 1
  · left
    exact (f.bill fp fq peak (fun _ => f.one_less full e) basis).trans
      (Nat.add_le_add_right ((Nat.mul_le_mul_right _ small).trans (one_mul _).le) _)
  right
  apply le_trans _ (Nat.add_le_add_right (Nat.mul_le_mul_right _ (f.due_cap e)) _)
  apply f.bill fp fq peak _ basis
  intro J h
  obtain ⟨K,k,ne⟩ : ∃ K ∈ f.due, J ≠ K := by
    by_contra! bad
    apply small
    apply le_trans (Finset.card_le_card (show f.due ⊆ {J} from
      fun u m => Finset.mem_singleton.mpr (bad u m).symm))
    simp
  obtain ⟨p,_⟩ := f.due_iff.mp h
  obtain ⟨q,_⟩ := f.due_iff.mp k
  exact f.three e full (p.exact_four q (by decide) f.trial.g.cov e ne) h



theorem size_floor (fp : Outside (flatWall r.F) r.y) (fq : Outside (fillWall r.F) r.y)
    (p : Highest (s.H f.b f.v) f.a) (a : Regular r s f.b)
    (g : Turn.Guide r.F (Turn.key s) r.y f.b) (e : Eligible (entries r.A) (entries r.N)) :
    s.block.card = 5 ∨ (s.block.card = 4 ∧ f.d = 3 ∧
      ∃ J ∈ f.due, J.card ≠ 4) := by
  have b := f.cost26 fp fq p a g e
  have d := f.degree
  have u := s.result_dim f.trial.circuit
  have c := f.block_cap
  have l : 4 ≤ s.block.card := by
    by_contra! h
    have t := Nat.mul_le_mul_right f.d (show 14 ≤ finrank ℂ s.Result by omega)
    rcases f.sharp_bill fp fq a.peak e b with w|w <;> omega
  by_cases h : s.block.card = 5
  · exact Or.inl h
  have t := Nat.mul_le_mul_right f.d (show 13 ≤ finrank ℂ s.Result by omega)
  have deg : f.d = 3 := by
    rcases f.sharp_bill fp fq a.peak e b with w|w <;> omega
  refine Or.inr ⟨by omega,deg,?_⟩
  by_contra! no
  have pay := fun J (m : J ∈ f.due) => f.three e (f.full fp fq a.peak) (no J m) m
  have w := f.bill fp fq a.peak pay b
  rw [deg,Nat.sub_self,mul_zero] at w
  rw [deg] at t
  omega

end Arc

end Rank41.Extra

#print axioms Rank41.Extra.Arc.one_less
#print axioms Rank41.Extra.Arc.size_floor
