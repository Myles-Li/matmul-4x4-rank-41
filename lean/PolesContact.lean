import PolesGrid

/-! # First variations in the physical kernel -/

noncomputable section
namespace Rank41.Poles
open Module Matrix Rank41.Incidence Radial Motion Extn
variable {n : ℕ} {r : Radial n}


structure Contact (r : Radial n) (b : V) (u : r.pairSpace) : Prop where
  cov : r.Covered
  small : finrank ℂ r.simult ≤ 14
  valid : r.family b u = 0
  free : FreeRow r.y b
  on : u ∈ r.onPlane b
  ne : u ≠ 0
  inj : Function.Injective (r.shot b u)

namespace Contact
variable {b : V} {u : r.pairSpace} (p : Contact r b u)
theorem of_twelve (g : r.Covered) (sm : finrank ℂ r.simult = 12)
    (f : FreeRow r.y b) (h : u ∈ r.onPlane b) (nu : u ≠ 0)
    (i : Function.Injective (r.shot b u)) : Contact r b u := by
  refine ⟨g,by omega,?_,f,h,nu,i⟩
  apply LinearMap.ext
  intro a
  rw [← show r.realWords.mkQ (r.shot b u (a,0,0)) = r.family b u a from
    r.shot_family b u _,LinearMap.zero_apply]
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  rw [← Twv.full_kernel sm]
  exact r.shot_simult g h ⟨_,rfl⟩

include p

theorem physical : r.family b u = 0 := p.valid

theorem injective : Function.Injective (r.physical b u) := by
  intro x y e
  apply p.inj
  rw [← (physical_at p.physical x).2,← (physical_at p.physical y).2,e]

theorem thin (x : T) : r.shot b u x ∈ r.thin b :=
  r.shot_thin p.cov p.small p.on p.inj x
    ⟨_,(physical_at p.physical x).1,(physical_at p.physical x).2⟩

theorem shift (sm : finrank ℂ r.simult = 12) (c : V) {v : r.pairSpace} (e : r.slice b v + r.slice c u = 0) (x : T) :
    r.shot b v x + send r.F (r.surface c x.1) u.val ∈ r.realWords := by
  have h : vecMul b v.val + vecMul c u.val = 0 :=
    congrArg (fun w : r.E => w.val.1) e
  have k : vecMul b (r.mate v) + vecMul c (r.mate u) = 0 :=
    congrArg (fun w : r.E => w.val.2) e
  have a := r.pair_rows (r.mate_eq u)
  have d := r.pair_rows (r.mate_eq v)
  rw [← Twv.full_kernel sm,shot_apply,Submodule.mem_inf]
  constructor
  · rw [r.memS,map_add,recover _ r.correct,recover _ r.correct,
      r.panel_mul _ _ _ d.1,r.surface_mul _ _ _ a.1,← vecMulVec_add,h,vecMulVec_zero]
    exact ⟨rfl,fun i hi => by rw [Pi.add_apply,send_apply,send_apply,
      r.panel_off p.cov _ _ _ (r.silent _ hi),r.surface_off p.cov _ _ _ (r.silent _ hi),
      zero_mul,zero_mul,add_zero]⟩
  · rw [LinearMap.mem_ker,map_add,r.exchange_pair (r.mate_eq v) _ (r.panel_off p.cov _ _),
      r.exchange_pair (r.mate_eq u) _ (r.surface_off p.cov _ _),
      r.panel_mul _ _ _ d.2,r.surface_mul _ _ _ a.2,← vecMulVec_add,k,vecMulVec_zero]

theorem read_shot (v : r.pairSpace) (x : T) :
    read r (r.panel b x) * word r v = r.shot b v x := by
  rw [read_scale,word_at,r.scale_x _ (r.panel_off p.cov _ _),shot_apply]

theorem square_zero (x y : T) :
    out r.F ((read r (r.panel b x) * read r (r.panel b y)) * word r u) = 0 := by
  rw [mul_assoc,p.read_shot,read_scale,← (physical_at p.physical y).2]
  change r.decode _ _ = 0
  rw [r.decode_x _ (r.panel_off p.cov _ _),r.panel_mul _ _ _ (physical_at p.physical y).1,
    show vecMul b (r.physical b u y) = 0 from (p.thin y).2,vecMulVec_zero]

theorem square_move (c : V) {v : r.pairSpace}
    (k : ∀ x : T, r.shot b v x + send r.F (r.surface c x.1) u.val ∈ r.realWords)
    (x y : T) :
    out r.F ((read r (r.panel b x) * read r (r.panel b y)) * word r v) =
      -(vecMulVec x.1 (vecMul c (r.physical b u y)) +
        vecMulVec y.1 (vecMul c (r.physical b u x))) := by
  rw [mul_assoc,p.read_shot,read_scale]
  exact decoded_move p.cov p.physical k y x

end Contact

end Rank41.Poles

#print axioms Rank41.Poles.Contact.physical
#print axioms Rank41.Poles.Contact.shift
#print axioms Rank41.Poles.Contact.square_zero
#print axioms Rank41.Poles.Contact.square_move
