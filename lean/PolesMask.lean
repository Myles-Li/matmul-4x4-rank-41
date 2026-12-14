import PolesIndependent
import CauProduct
import ActiveWords

/-! # Products on the visible labels of a short pencil -/

noncomputable section
namespace Rank41.Poles
open Module Matrix Rank41.Incidence Radial Motion Extn
variable {n : ℕ} {r : Radial n}


open Rank41.Cauchy

theorem short_products {t : Words n} {W : Submodule ℂ (Words n)}
    (d : finrank ℂ W = 6) (p : Free (LinearMap.mulLeft ℂ t) W)
    (a : finrank ℂ ↥(W ⊔ W.map (LinearMap.mulLeft ℂ t)) ≤ 7) :
    finrank ℂ ↥(W * W) ≤ 11 := by
  let D := LinearMap.mulLeft ℂ t
  let S := W ⊓ W.comap D
  have e : finrank ℂ S + 1 = finrank ℂ W :=
    (p.step (by omega) le_sup_left le_sup_right (by rw [d]; exact a)).2
  have m : S.map D ≤ W := Submodule.map_le_iff_le_comap.mpr inf_le_right
  obtain ⟨_,h⟩ := chain_cover (p.mono (show S ≤ W from inf_le_left))
    inf_le_left m e.ge
  exact (product_size h h).trans (by omega)

open scoped Classical

def missed (r : Radial n) (B : r.pairSpace) : Finset (Fin n) :=
  Finset.univ.filter fun i => r.F.right i B.val = 0 ∧ i ∉ r.I

theorem missed_iff {B : r.pairSpace} {i : Fin n} :
    i ∈ missed r B ↔ r.F.right i B.val = 0 ∧ i ∉ r.I := by
  simp [missed]

theorem missed_word {B : r.pairSpace} {i : Fin n} :
    i ∈ missed r B ↔ word r B i = 0 ∧ i ∉ r.I := by
  rw [missed_iff,word_at,send_apply]
  constructor
  · rintro ⟨h,m⟩
    exact ⟨by rw [h,mul_zero],m⟩
  rintro ⟨h,m⟩
  exact ⟨(mul_eq_zero.mp h).resolve_left (fun e => m ((mem_zeros _ _).mpr e)),m⟩

theorem squares_off (b : V) (i : Pair) : squares r b i ∈ supportedOff r.I := by
  apply (off_iff _ _).mpr
  intro k hk
  rw [squares,Pi.mul_apply,read_off _ hk,zero_mul]

theorem lost_labels {b : V} {B : r.pairSpace} (p : Contact r b B)
    (l : LinearIndependent ℂ (squares r b))
    (sm : finrank ℂ ↥(LinearMap.range (r.shot b B) * LinearMap.range (r.shot b B)) ≤ 11) :
    10 ≤ (missed r B).card := by
  let S := Submodule.span ℂ (Set.range (squares r b))
  let W := LinearMap.range (r.shot b B)
  let w := word r B
  let H := LinearMap.mulLeft ℂ (w*w)
  have sub : S ≤ supportedOff r.I := Submodule.span_le.mpr (by
    rintro _ ⟨q,rfl⟩
    exact squares_off _ _)
  have low : finrank ℂ S = 21 := (finrank_span_eq_card l).trans pair_card
  have le : S.map H ≤ W * W := by
    apply Submodule.map_le_iff_le_comap.mpr
    apply Submodule.span_le.mpr
    rintro _ ⟨q,rfl⟩
    change w*w*(read r _ * read r _) ∈ W * W
    rw [mul_comm (w*w),mul_mul_mul_comm]
    exact Submodule.mul_mem_mul ⟨_,(p.read_shot _ _).symm⟩ ⟨_,(p.read_shot _ _).symm⟩
  have high := (Submodule.finrank_mono le).trans sm
  let L := (coordinateMap (missed r B)).domRestrict S
  have inj : Function.Injective ((H.domRestrict S).prod L) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro u e
    have a : H u.val = 0 := congrArg Prod.fst e
    have k : L u = 0 := congrArg Prod.snd e
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ r.I
    · exact (off_iff _ _).mp (sub u.property) i hi
    by_cases m : w i = 0
    · exact congrFun k ⟨i,missed_word.mpr ⟨m,hi⟩⟩
    change w*w*u.val = 0 at a
    exact (mul_eq_zero.mp (congrFun a i)).resolve_left (mul_ne_zero m m)
  have b₁ := rk_prod (H.domRestrict S) L
  have b₂ := Submodule.finrank_le (LinearMap.range L)
  rw [finrank_pi,Fintype.card_coe] at b₂
  rw [← LinearMap.range_domRestrict] at high
  unfold rk at b₁
  rw [LinearMap.finrank_range_of_inj inj] at b₁
  omega

end Rank41.Poles

#print axioms Rank41.Poles.short_products
#print axioms Rank41.Poles.lost_labels

