import ExtraSplit

/-! # The paired kernel determines a correction in a general direction -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter

variable {n : ℕ} {r : Radial n} {b : V} {B : r.pairSpace} {w : Words n}


def FreeAt (r : Radial n) (b : V) := ∀ u ∈ r.onPlane b, r.family b u = 0 → u = 0

theorem free_general (h : ∃ b, FreeAt r b) : General (FreeAt r) := by
  refine ⟨h,?_⟩
  let A : V →ₗ[ℂ] r.pairSpace →ₗ[ℂ] (r.E × (V →ₗ[ℂ] r.wordQuot)) :=
    { toFun b := (r.pairedGrid.flip b).prod (r.family b)
      map_add' a b := by rw [map_add,map_add]; rfl
      map_smul' t a := by rw [map_smul,map_smul]; rfl }
  intro b hb c
  have i : Function.Injective (A b) := (injective_iff_map_eq_zero _).mpr (by
    intro u e
    exact hb u (congrArg Prod.fst e) (congrArg Prod.snd e))
  filter_upwards [keep_injective (A b) (A c) i] with t ht u hu e
  rw [← map_smul,← map_sub A] at ht
  exact (injective_iff_map_eq_zero _).mp ht u (Prod.ext hu e)

namespace Split
variable (s : Split r)

def coefficient (b : V) (B : r.pairSpace) : Extn.Form := s.β.comp (r.shot b B)
def test (b : V) (B : r.pairSpace) : T →ₗ[ℂ] V := (atRow b).comp (s.body.comp (r.shot b B))

theorem needed (g : r.Covered) (h : FreeAt r b) (m : B ∈ r.onPlane b) (ne : B ≠ 0) :
    s.coefficient b B ≠ 0 := by
  intro e
  apply ne
  apply h _ m
  apply LinearMap.ext
  intro a
  let t : T := (a,0,0)
  have x := s.rem _ (r.shot_simult g m ⟨t,rfl⟩)
  rw [show s.β (r.shot b B t) = 0 from LinearMap.congr_fun e t,zero_smul,sub_zero] at x
  change r.family b B t.1 = 0
  rw [← r.shot_family]
  exact (Submodule.Quotient.mk_eq_zero _).mpr x

theorem balanced (g : r.Covered) (m : B ∈ r.onPlane b) :
    Extn.Balanced (s.K b) (s.test b B) (s.coefficient b B) := by
  have t (x y : T) : r.decode (r.panel b x) (r.shot b B y) =
      vecMulVec x.1 (s.test b B y) + s.coefficient b B y • s.K b x.1 :=
    (r.read_panel (r.shot_simult g m ⟨y,rfl⟩) _ _).trans
      (s.act g (r.shot_simult g m ⟨y,rfl⟩) _ _)
  intro x y
  rw [← t,← t,shot_apply,shot_apply,decode_exchange]

theorem point (g : r.Covered) (more : finrank ℂ r.E < finrank ℂ r.pairSpace)
    (h : FreeAt r b) : ∃ v, Adjust (s.K b) v := by
  obtain ⟨B,m,nb⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := r.slice b) more)
  have d := s.needed g h m nb
  by_cases k : Extn.Reduced (s.K b)
  · obtain ⟨M,e⟩ := ((s.balanced g m).tied k).outer d
    let j := LinearMap.inl ℂ V (ℂ × ℂ)
    refine ⟨0,(s.coefficient b B).comp j,M,?_⟩
    intro x
    change s.K b x - vecMulVec x 0 = _
    rw [vecMulVec_zero,sub_zero]
    exact e (j x)
  unfold Extn.Reduced at k
  push Not at k
  obtain ⟨v,f,C,e,_⟩ := k
  refine ⟨-v,f,C,fun x => ?_⟩
  change s.K b x - vecMulVec x (-v) = _
  rw [vecMulVec_neg,sub_neg_eq_add,e]

end Split

end Rank41.Extra

#print axioms Rank41.Extra.free_general
#print axioms Rank41.Extra.Split.point
