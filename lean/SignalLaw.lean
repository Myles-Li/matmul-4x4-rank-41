import LayerMotion

/-! # Differentiated exchange for ordinary multipliers -/

noncomputable section
namespace Rank41.Radial
open Module Matrix Rank41.Incidence
variable {n : ℕ} (r : Radial n)

open Motion


variable {r} {b : V} {B C W A : r.pairSpace}

theorem signal_move (g : r.Covered) (h : B ∈ r.ordinary b)
    {c : V}
    (k : ∀ u : T, r.shot b C u + send r.F (r.surface c u.1) B.val ∈ r.layer)
    (u v : T) :
    r.decode (r.panel b v) (r.shot b C u) =
      -(vecMulVec v.1 (r.signal c (r.shot b B u)) +
        vecMulVec u.1 (r.signal c (r.shot b B v))) := by
  let H := fun t => r.signal c (r.shot b B t)
  let K := fun t => r.signal b (r.shot b C t + send r.F (r.surface c t.1) B.val)
  have eq (t s : T) : r.decode (r.panel b s) (r.shot b C t) +
      vecMulVec t.1 (H s) = vecMulVec s.1 (K t) := by
    have q := r.read_layer (k t) b s
    rw [map_add,decode_exchange,← r.shot_apply b B s,
      (r.layer_iff.mp (r.ordinary_shot g h s)).2] at q
    exact q
  have sy (t s : T) : r.decode (r.panel b s) (r.shot b C t) =
      r.decode (r.panel b t) (r.shot b C s) := r.decode_exchange _ _ _
  have z := swap_rows (fun t => K t + H t) (by
    intro s t
    rw [vecMulVec_add,vecMulVec_add,← eq,← eq,sy]
    abel)
  have f := eq u v
  rw [eq_neg_of_add_eq_zero_left (z u),vecMulVec_neg] at f
  exact (eq_sub_of_add_eq f).trans (by unfold H; abel)

theorem signal_law (g : r.Covered) (bq : r.Fluid b) (h : A ∈ r.ordinary b)
    (s : ∀ k, r.F.right k B.val = 0 → r.F.right k A.val = 0)
    {p q u v : T} (m : r.shot b B p = r.shot b W q) (l : r.shot b B u = r.shot b W v)
    (i : Fin 4) (c : V) :
    r.signal c (r.shot b A (coord i p • v + coord i v • p - (coord i u • q + coord i q • u))) = 0 := by
  obtain ⟨C,hc,k⟩ := bq A h.2 c
  have a := match_decode (fun j hj => hc j (s _ hj)) m l
  rw [signal_move g h k,signal_move g h k,neg_inj] at a
  rw [map_sub,map_sub,sub_eq_zero]
  simp only [map_add,map_smul]
  funext j
  exact congrArg (fun M : Mat4 => M i j) a

variable (r)
def fan (b : V) (t : T) : r.pairSpace →ₗ[ℂ] Words n :=
  (send r.F (r.panel b t)).comp r.pairSpace.subtype

theorem fan_apply (b : V) (t : T) (A : r.pairSpace) : r.fan b t A = r.shot b A t := rfl

theorem fan_inj (p : r.Normal b) {t : T} (nt : t ≠ 0) : Function.Injective (r.fan b t) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro D e
  by_contra h
  exact nt (r.faithful p (r.pair_le D.property) (fun v => h (Subtype.ext v)) e)

theorem separate_base (g : r.Covered) {w : Words n}
    (h : w ∈ r.realWords) (z : ∀ c, r.signal c w = 0) : w = 0 := by
  obtain ⟨D,hd,rfl⟩ := r.in_real.mp h
  have d : D = 0 := by
    apply Matrix.vecMul_injective
    funext c
    change vecMul c D = vecMul c 0
    rw [vecMul_zero,← r.base_signal g hd c,z]
  rw [d,map_zero]

theorem joint_zero (g : r.Covered) (p : r.Normal b)
    (d : finrank ℂ r.layer < 12 + finrank ℂ (r.ordinary b))
    {t : T} (z : ∀ A ∈ r.ordinary b, ∀ c, r.signal c (r.shot b A t) = 0) : t = 0 := by
  by_contra nt
  let D := LinearMap.range ((r.fan b t).domRestrict (r.ordinary b))
  have sub : D ⊔ r.realWords ≤ r.layer :=
    sup_le (by rintro _ ⟨⟨a,ha⟩,rfl⟩; exact r.ordinary_shot g ha t) (r.base_sub g)
  have low : D ⊓ r.realWords = ⊥ := by
    apply eq_bot_iff.mpr
    rintro _ ⟨⟨⟨a,ha⟩,rfl⟩,h⟩
    exact r.separate_base g h (z _ ha)
  have a := Submodule.finrank_mono sub
  have e := Submodule.finrank_sup_add_finrank_inf_eq D r.realWords
  have dim : finrank ℂ D = finrank ℂ (r.ordinary b) :=
    LinearMap.finrank_range_of_inj (f := (r.fan b t).domRestrict (r.ordinary b))
      (fun _ _ h => Subtype.ext (r.fan_inj p nt h))
  rw [low,finrank_bot,dim,r.dim_real] at e
  omega

end Rank41.Radial

#print axioms Rank41.Radial.signal_law
#print axioms Rank41.Radial.joint_zero
