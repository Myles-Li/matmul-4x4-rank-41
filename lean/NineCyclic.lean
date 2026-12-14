import NineAdjustment
import NineTrace

/-! # Generation by the extra coordinate -/

noncomputable section
namespace Rank41.Nine
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv
open CoefficientRankSum RectangularCompletion

variable {r s : Radial 40} {t : Twv.Frame r}


variable {Y S : Type} [AddCommGroup Y] [Module ℂ Y] [FiniteDimensional ℂ Y]
    [AddCommGroup S] [Module ℂ S] [FiniteDimensional ℂ S]

abbrev extendSpace (Y : Type) := Y × ℂ

variable (Y) in
def start : extendSpace Y := (0,1)

abbrev projY (Y : Type) [AddCommGroup Y] [Module ℂ Y] : extendSpace Y →ₗ[ℂ] Y :=
  LinearMap.fst ℂ _ _

namespace Slides
variable {L D E : Y →ₗ[ℂ] S} {W : Submodule ℂ S} (h : Slides L D E W)
include h

theorem cyclic {A B : End ℂ (extendSpace Y)}
    (d : ∀ x, L (A x).1 = D x.1) (e : ∀ x, L (B x).1 = E x.1)
    (n : (A (start Y)).1 ≠ 0)
    (f : (B (start Y)).1 ∉ Submodule.span ℂ {(A (start Y)).1}) :
    Generates A B (start Y) := by
  intro U g a b
  have l : L (A (start Y)).1 = 0 := (d _).trans (map_zero D)
  have j : L (B (start Y)).1 = 0 := (e _).trans (map_zero E)
  have t : U.map (projY Y) = ⊤ := by
    have sub : LinearMap.ker L ≤ U.map (projY Y) := by
      intro y p
      obtain ⟨u,v,rfl⟩ := Ten.pair_expansion h.two.le l n j f y p
      exact ⟨_,U.add_mem (U.smul_mem u (a _ g)) (U.smul_mem v (b _ g)),rfl⟩
    have closed : ∀ x ∈ U.map (projY Y), D x ∈ (U.map (projY Y)).map L ∧
        E x ∈ (U.map (projY Y)).map L := by
      rintro _ ⟨x,m,rfl⟩
      exact ⟨⟨_,⟨_,a x m,rfl⟩,d x⟩,⟨_,⟨_,b x m,rfl⟩,e x⟩⟩
    apply h.generate _ sub closed
    rw [← h.delta_eq]
    rintro _ ⟨⟨x,y⟩,rfl⟩
    exact Submodule.sub_mem _ (closed _ (sub x.property)).2 (closed _ (sub y.property)).1
  apply top_unique
  intro x _
  obtain ⟨w,m,c⟩ := t.ge (show x.1 ∈ (⊤ : Submodule ℂ Y) from Submodule.mem_top)
  have z : w + (x.2 - w.2) • start Y = x := by
    apply Prod.ext
    · change w.1 + (x.2 - w.2) • (0 : Y) = x.1
      rw [smul_zero,add_zero];exact c
    change w.2 + (x.2 - w.2) * 1 = x.2
    rw [mul_one];abel
  exact z ▸ U.add_mem m (U.smul_mem _ g)

theorem operators : ∃ A B : End ℂ (extendSpace Y),
    (∀ x, L (A x).1 = D x.1) ∧ (∀ x, L (B x).1 = E x.1) ∧
    Generates A B (start Y) ∧ ∀ x, A (B x) = B (A x) := by
  obtain ⟨a,b,ha,hb,k,n,f⟩ := h.generator
  obtain ⟨P,Q,p,q,m⟩ := h.adjust
  let Z := LinearMap.snd ℂ Y ℂ
  let R := P.comp (projY Y) + Z.smulRight a
  let T := Q.comp (projY Y) + Z.smulRight b
  have u (x) : L (R x) = D x.1 := by
    change L (P x.1 + x.2 • a) = _
    rw [map_add,map_smul,ha,smul_zero,add_zero,p]
  have v (x) : L (T x) = E x.1 := by
    change L (Q x.1 + x.2 • b) = _
    rw [map_add,map_smul,hb,smul_zero,add_zero,q]
  let M := P.comp T - Q.comp R
  have g (x) : L (M x) = 0 := by
    change L (P (T x) - Q (R x)) = 0
    rw [map_sub,p,q]
    change D (Q x.1 + x.2 • b) - E (P x.1 + x.2 • a) = 0
    rw [map_add,map_add,map_smul,map_smul,k,m,sub_self]
  obtain ⟨i,j,l⟩ := h.split_defect ha hb n f (P := M) g
  let A := R.prod i
  let B := T.prod j
  have x : (A (start Y)).1 = a := by
    change P 0 + (1 : ℂ) • a = a
    rw [map_zero,one_smul,zero_add]
  have y : (B (start Y)).1 = b := by
    change Q 0 + (1 : ℂ) • b = b
    rw [map_zero,one_smul,zero_add]
  have c : Generates A B (start Y) := h.cyclic u v (by rwa [x]) (by rwa [x,y])
  refine ⟨A,B,u,v,c,commutes (l := i.comp B - j.comp A) c ?_⟩
  apply LinearMap.ext
  intro w
  apply Prod.ext
  · change (P (T w) + j w • a) - (Q (R w) + i w • b) =
      (i (B w) - j (A w)) • (0 : Y)
    have e : P (T w) - Q (R w) = i w • b - j w • a := l w
    rw [smul_zero,sub_eq_iff_eq_add.mp e]
    abel
  change i (B w) - j (A w) = (i (B w) - j (A w)) * 1
  rw [mul_one]

end Slides

end Rank41.Nine

#print axioms Rank41.Nine.Slides.operators
