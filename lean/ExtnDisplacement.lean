import ExtnTrace

/-! # An angular displacement detects quadratics through two scalar entries -/

noncomputable section
namespace Rank41.Extn
open Module Matrix Rank41.Incidence Radial Motion Pencil Filter
variable {n : ℕ} (r : Radial n)

def Allows (r : Radial n) (b : V) (B : r.pairSpace) (s : SquareOf (heat r b B)) (p : Form) :=
  ∀ c : V, ∃ C : r.pairSpace,
    (∀ i, r.F.right i B.val = 0 → r.F.right i C.val = 0) ∧
    ∃ (v : T →ₗ[ℂ] V) (f g : Form) (G : Channel), (∀ x ∈ joint s.l p, G x = 0) ∧
      ∀ x, energy r b (variation r b c B C x) =
        rowsAt head (v x) + (f x • heat r b B s.x + g x • G)

variable {r} {b : V} {B : r.pairSpace} {Q : Quad}
    {s : SquareOf (heat r b B)} {p : Form}

theorem Allows.signal (m : B ∈ r.onPlane b) (a : Good r b) (d : Allows r b B s p)
    (q : Sym Q) (fit : Fits r b B Q)
    (l : Q s.l ∈ joint s.l p) (k : Q p ∈ joint s.l p) (c : V) :
    ∃ v, ∀ i, r.signal c (diffWord r B b s (Q (coord i))) = (Q s.l).1 i • v := by
  obtain ⟨C,hC,v,f,g,G,sg,e⟩ := d c
  let H := (r.signal c).comp (diffWord r B b s)
  let F := field r c (r.shot b B s.x)
  let R := v + H
  let value := fun x y : T => vecMulVec y.1 (R x) + f x • s.l y • s.C + g x • G y + s.l x • F y
  have eq (x y) : value x y = heat r b C x y + (vecMulVec x.1 (H y) + s.l y • F x) +
      (vecMulVec y.1 (H x) + s.l x • F y) := by
    have he := LinearMap.congr_fun (e x) y
    rw [energy_variation,diffWord_field a m s,LinearMap.add_apply,rowsAt_apply,
      LinearMap.add_apply,LinearMap.smul_apply,LinearMap.smul_apply,s.eq,s.unit,one_smul] at he
    change _ = (heat r b C x y + (vecMulVec x.1 (r.signal c (diffWord r B b s y)) +
      s.l y • field r c (r.shot b B s.x) x)) + _
    rw [he]
    change vecMulVec y.1 (v x + H x) + _ + _ + _ =
      vecMulVec y.1 (v x) + _ + _
    rw [vecMulVec_add]
    abel
  have sw (x y) : value x y = value y x := by rw [eq,eq,heat_swap r b C x y]; abel
  let w : Angular := ⟨s.l,p,s.x,s.unit,s.C,G,sg,R,f,g,F,sw⟩
  have mc : Fits r b C Q := fun i hi => fit i (mt (hC i) hi)
  exact ⟨_,w.propagate q l k H _ (heat_contract r b C mc) eq⟩

def raised (i : Fin 4) : T := (Pi.single i 1,0,0)

theorem head_expansion (l : Form) (h : ∀ u v, l (radial u v) = 0) :
    ∑ i, l (raised i) • coord i = l := by
  apply LinearMap.ext
  intro x
  have t : ∑ i, x.1 i • raised i = x - radial x.2.1 x.2.2 := by
    apply Prod.ext
    · change head (∑ i, x.1 i • raised i) = _
      rw [map_sum]
      funext j
      simp [raised,radial,Finset.sum_apply,Pi.single_apply,head]
    · change tail (∑ i, x.1 i • raised i) = _
      rw [map_sum]
      simp [raised,radial,tail]
  have e := congrArg l t
  rw [map_sum,map_sub,h,sub_zero] at e
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
  convert e using 1
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,smul_eq_mul,mul_comm]; rfl

theorem SquareOf.radial_zero (a : Good r b) (m : B ∈ r.onPlane b)
    (s : SquareOf (heat r b B)) (u v : ℂ) : s.l (radial u v) = 0 := by
  apply (s.zero_iff _).mp
  have h := r.shot_simult a.cov m (show r.shot b B s.x ∈ LinearMap.range (r.shot b B)
    from ⟨_,rfl⟩)
  have e : heat r b B s.x (radial u v) = 0 := by
    rw [heat_apply,energy_eq _ h,field_apply]
    change r.decode (r.surface b 0) _ = 0
    rw [map_zero,← readOut_apply,map_zero]; rfl
  rw [s.eq,s.unit,one_smul] at e
  exact (s.zero_iff _).mpr ((smul_eq_zero.mp e).resolve_right s.nonzero)

theorem Allows.detect (a : Good r b) (m : B ∈ r.onPlane b) (nB : B ≠ 0)
    (d : Allows r b B s p) (q : Sym Q) (fit : Fits r b B Q)
    (l : Q s.l ∈ joint s.l p) (k : Q p ∈ joint s.l p) : Q = 0 := by
  have zero (x : T) (hx : s.l x = 0)
      (h : ∀ c, r.signal c (diffWord r B b s x) = 0) : x = 0 := by
    have e := r.separate_base a.cov (diffWord_thin a m s x).1 h
    rw [diffWord_apply,hx,zero_smul,sub_zero] at e
    exact r.faithful a.normal (r.pair_le B.property) (fun e => nB (Subtype.ext e)) e
  have e : Q s.l = 0 := by
    apply zero _ (joint_left l)
    intro c
    obtain ⟨v,hv⟩ := d.signal m a q fit l k c
    have eq := head_expansion s.l (SquareOf.radial_zero a m s)
    have t := LinearMap.congr_fun eq (Q s.l)
    simp only [LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul] at t
    conv_lhs => arg -1; arg -1; arg -1; rw [← eq]
    rw [map_sum,map_sum,map_sum]
    simp only [map_smul,hv,smul_smul]
    rw [← Finset.sum_smul]
    exact (congrArg (fun z : ℂ => z • v) (t.trans (joint_left l))).trans (zero_smul _ _)
  apply tail_zero a.cov a.normal nB q fit
  intro i
  apply zero _ (by rw [q,e,map_zero])
  intro c
  obtain ⟨v,hv⟩ := d.signal m a q fit l k c
  rw [hv,e]
  exact zero_smul _ _

end Rank41.Extn

#print axioms Rank41.Extn.Allows.detect
