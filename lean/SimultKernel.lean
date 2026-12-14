import MovingPanel

/-! # The simultaneous kernel and its physical subspace -/

noncomputable section
namespace Rank41.Radial
open Module Matrix Rank41.Incidence
variable {n : ℕ} (r : Radial n)

open Motion


abbrev Words (n : ℕ) := Word ℂ (Fin n)

abbrev realWords : Submodule ℂ (Words n) := r.U.map (send r.F r.X)
abbrev simult : Submodule ℂ (Words n) := r.S ⊓ LinearMap.ker (r.decode r.P)

theorem in_real {w : Words n} : w ∈ r.realWords ↔
    ∃ B : Mat4, vecMul r.y B = 0 ∧ send r.F r.X B = w := Iff.rfl

theorem dim_real : finrank ℂ r.realWords = 12 := by
  let L := (send r.F r.X).domRestrict r.U
  have inj : Function.Injective L := fun _ _ h => Subtype.ext (r.xinj h)
  have eq : r.realWords = LinearMap.range L := by
    ext w
    constructor
    · rintro ⟨B,m,rfl⟩; exact ⟨⟨B,m⟩,rfl⟩
    · rintro ⟨B,rfl⟩; exact ⟨_,B.property,rfl⟩
  rw [eq,LinearMap.finrank_range_of_inj inj,r.dimU]

theorem real_sub : r.realWords ≤ r.simult := by
  rintro _ ⟨B,hB,rfl⟩
  refine ⟨r.x_mem ⟨B,hB⟩,?_⟩
  change r.decode r.P (send r.F r.X B) = 0
  rw [decode_x _ _ (r.g.pure_respects r.pure),vecMulVec_mul,
    show vecMul r.y B = 0 from hB,vecMulVec_zero]

theorem dim_simult :
    16 + r.I.card + finrank ℂ r.J + finrank ℂ r.simult = n := by
  have eq : (LinearMap.ker r.shift).map r.S.subtype = r.simult := by
    ext w
    constructor
    · rintro ⟨u,e,rfl⟩
      exact ⟨u.property,e⟩
    · rintro ⟨m,h⟩
      exact ⟨⟨_,m⟩,h,rfl⟩
  rw [← eq,Submodule.finrank_map_subtype_eq,add_assoc (16 + _),
    show finrank ℂ r.J + finrank ℂ (LinearMap.ker r.shift) = finrank ℂ r.S from
      r.shift.finrank_range_add_finrank_ker,r.dimS]

def slice (b : V) : r.pairSpace →ₗ[ℂ] r.E := (LinearMap.applyₗ b).comp r.pairedGrid

abbrev onPlane (b : V) := LinearMap.ker (r.slice b)

theorem onPlane_iff {b : V} {B : r.pairSpace} :
    B ∈ r.onPlane b ↔ vecMul b B.val = 0 ∧ vecMul b (r.mate B) = 0 := by
  constructor
  · intro h
    have k : (vecMul b B.val,vecMul b (r.mate B)) = (0,0) :=
      congrArg Subtype.val (show r.slice b B = 0 from h)
    exact Prod.mk.inj k
  · rintro ⟨u,v⟩
    exact LinearMap.mem_ker.mpr (Subtype.ext (Prod.ext u v))

theorem dim_onPlane (b : V) : finrank ℂ r.pairSpace ≤ finrank ℂ r.E + finrank ℂ (r.onPlane b) :=
  (r.slice b).finrank_range_add_finrank_ker.symm.le.trans
    (Nat.add_le_add (Submodule.finrank_le _) le_rfl)

def shot (b : V) (B : r.pairSpace) : T →ₗ[ℂ] Words n :=
  (pack r.F B.val).comp (r.panel b)

theorem shot_apply (b : V) (B : r.pairSpace) (t : T) :
    r.shot b B t = send r.F (r.panel b t) B.val := rfl

theorem shot_simult (g : r.Covered) {b : V} {B : r.pairSpace} (e : B ∈ r.onPlane b) :
    LinearMap.range (r.shot b B) ≤ r.simult := by
  rintro _ ⟨t,rfl⟩
  have h := (r.onPlane_iff.mp e)
  have a := r.pair_rows (r.mate_eq B)
  rw [shot_apply]
  constructor
  · change send r.F (r.panel b t) B.val ∈ r.S
    rw [memS,recover _ r.correct,panel_mul _ _ _ _ a.1,h.1,vecMulVec_zero]
    exact ⟨rfl, fun k hk => by rw [send_apply,r.panel_off g _ _ k (r.silent _ hk),zero_mul]⟩
  · change r.decode r.P (send r.F (r.panel b t) B.val) = 0
    rw [r.exchange_pair (r.mate_eq B) _ (r.panel_off g _ _),
      panel_mul _ _ _ _ a.2,h.2,vecMulVec_zero]

end Rank41.Radial

#print axioms Rank41.Radial.dim_simult
#print axioms Rank41.Radial.shot_simult
