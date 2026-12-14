import ExtnAngular

/-! # Contracting the differentiated exchange on a quadratic relation -/

noncomputable section
namespace Rank41.Extn
open Module Matrix Rank41.Incidence Radial Motion Pencil Filter
variable {n : ℕ} (r : Radial n)

def entry (i j : Fin 4) : Mat4 →ₗ[ℂ] ℂ where
  toFun M := M i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem contract_entry (Q : Quad) (H : T → T → Mat4) (i j : Fin 4) :
    contract Q H i j = contract Q (fun x y => H x y i j) :=
  map_sum (entry i j) (fun k => H (bas k) (Q (bas.coord k))) Finset.univ

theorem contract_rows (Q : Quad) (H : T →ₗ[ℂ] V) (i j : Fin 4) :
    contract Q (fun x y => vecMulVec x.1 (H y)) i j = H (Q (coord i)) j := by
  rw [contract_entry]
  exact contract_mul Q (coord i) ((LinearMap.proj j).comp H)

theorem contract_rows' {Q : Quad} (q : Sym Q) (H : T →ₗ[ℂ] V) (i j : Fin 4) :
    contract Q (fun x y => vecMulVec y.1 (H x)) i j = H (Q (coord i)) j := by
  rw [contract_entry]
  exact contract_right q (coord i) ((LinearMap.proj j).comp H)

theorem Angular.propagate (a : Angular) {Q : Quad} (q : Sym Q)
    (l : Q a.l ∈ joint a.l a.p) (p : Q a.p ∈ joint a.l a.p)
    (H : T →ₗ[ℂ] V) (D : T → T → Mat4) (z : contract Q D = 0)
    (e : ∀ x y, a.value x y = D x y + (vecMulVec x.1 (H y) + a.l y • a.F x) +
      (vecMulVec y.1 (H x) + a.l x • a.F y))
    (i : Fin 4) : H (Q (coord i)) = (Q a.l).1 i • a.R a.u := by
  have t := a.contraction q l p
  rw [contract_congr e,contract_add,contract_add,contract_add Q
    (fun x y => vecMulVec x.1 (H y)),contract_add Q (fun x y => vecMulVec y.1 (H x)),
    z,zero_add,contract_right q a.l a.F,contract_smul Q a.l a.F,two_smul] at t
  funext j
  have h := congrArg (fun M : Mat4 => M i j) t
  simp only [Matrix.add_apply,contract_rows,contract_rows' q,Pi.smul_apply,smul_eq_mul] at h ⊢
  change _ = (Q a.l).1 i * (a.R a.u) j
  change (_ + _) + (_ + _) = (Q a.l).1 i * (a.R a.u) j + _ +
    ((Q a.l).1 i * (a.R a.u) j + _) at h
  linear_combination h / 2

variable {r} {b c : V} {B C : r.pairSpace} {Q : Quad}

theorem energy_variation (r : Radial n) (b c : V) (B C : r.pairSpace) (x y : T) :
    energy r b (variation r b c B C x) y =
      heat r b C x y + field r c (r.shot b B y) x := by
  rw [variation,LinearMap.add_apply,map_add,LinearMap.add_apply,heat_apply,
    energy_apply,field_apply,energy_apply]
  change _ + r.decode (r.panel b y) (send r.F (r.surface c x.1) B.val) =
    _ + r.decode (r.surface c x.1) (send r.F (r.panel b y) B.val)
  rw [r.decode_exchange _ (r.surface c x.1)]

def diffWord (r : Radial n) (B : r.pairSpace) (b : V) (s : SquareOf (heat r b B)) :
    T →ₗ[ℂ] Words n := r.shot b B - s.l.smulRight (r.shot b B s.x)

theorem diffWord_apply (s : SquareOf (heat r b B)) (x : T) :
    diffWord r B b s x = r.shot b B x - s.l x • r.shot b B s.x := rfl

theorem diffWord_thin (a : Good r b) (m : B ∈ r.onPlane b)
    (s : SquareOf (heat r b B)) (x : T) : diffWord r B b s x ∈ r.thin b := by
  rw [diffWord_apply]
  refine thin_energy a.cov a.indep (r.simult.sub_mem (r.shot_simult a.cov m ⟨x,rfl⟩)
    (r.simult.smul_mem _ (r.shot_simult a.cov m ⟨_,rfl⟩))) ?_
  rw [map_sub,map_smul,← heat_apply,← heat_apply]
  apply LinearMap.ext
  intro y
  rw [LinearMap.sub_apply,LinearMap.smul_apply,s.eq,s.eq,s.unit,one_smul,sub_self]
  rfl

theorem diffWord_field (a : Good r b) (m : B ∈ r.onPlane b)
    (s : SquareOf (heat r b B)) (x y : T) (c : V) :
    field r c (r.shot b B x) y = vecMulVec y.1 (r.signal c (diffWord r B b s x)) +
      s.l x • field r c (r.shot b B s.x) y := by
  have t := ((r.layer_iff.mp (r.base_sub a.cov (diffWord_thin a m s x).1)).2 c y.1)
  rw [field_apply,field_apply,← t,diffWord_apply,map_sub,map_smul,sub_add_cancel]

end Rank41.Extn

#print axioms Rank41.Extn.Angular.propagate
