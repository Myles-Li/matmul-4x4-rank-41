import MinorPrice
import PolesWall
import MinorThin

/-! # Joint image and missed columns share a nine-dimensional budget -/

noncomputable section
namespace Rank41.Minor
open Module Matrix Rank41.Incidence

open Radial Motion Filter


open Extn Poles Pencil
variable {r : Radial 40} {b : V} {B C : r.pairSpace}

def visiblePart (r : Radial 40) (s : Finset (Fin 40)) : Words 40 →ₗ[ℂ] Words 40 :=
  LinearMap.pi fun i => if i ∈ s then (r.F.left i r.X)⁻¹ • LinearMap.proj i else 0

theorem visible_at (a : V) (h : a ∈ domain r.y b) :
    LinearMap.range (Cub.reads r.F (batch r B C) a) ≤
      (r.thin b).map (visiblePart r (batch r B C)) := by
  rintro _ ⟨v,rfl⟩
  have e : r.y ⬝ᵥ a = 0 := h.1
  have p : b ⬝ᵥ a = 0 := h.2
  refine ⟨send r.F r.X (vecMulVec a v),?_,?_⟩
  · refine ⟨⟨_,by change vecMul r.y (vecMulVec a v) = 0; rw [vecMul_vecMulVec,e,zero_smul],rfl⟩,?_⟩
    change vecMul b (r.splitWord (send r.F r.X (vecMulVec a v))) = 0
    rw [r.splitWord_eq,vecMul_vecMulVec,p,zero_smul]
  funext i
  by_cases m : i ∈ batch r B C
  · have live := r.active_nonzero i (missed_iff.mp (Finset.mem_inter.mp m).1).2
    rw [test_eq m]
    simp only [visiblePart,LinearMap.pi_apply,if_pos m,LinearMap.smul_apply,LinearMap.proj_apply,
      smul_eq_mul,send_apply,inv_mul_cancel_left₀ live]
  simp [visiblePart,Cub.reads,maskRows,m]

theorem silenced : joint r b B C ≤ LinearMap.ker (visiblePart r (batch r B C)) := by
  intro w m
  obtain ⟨_,⟨x,rfl⟩,_,⟨y,rfl⟩,rfl⟩ := Submodule.mem_sup.mp m
  apply LinearMap.mem_ker.mpr
  funext i
  by_cases h : i ∈ batch r B C
  · obtain ⟨l,k⟩ := Finset.mem_inter.mp h
    simp [visiblePart,h,shot_apply,send_apply,(missed_iff.mp l).1,(missed_iff.mp k).1]
  simp [visiblePart,h]

theorem price_and_size (g : r.Covered) (sm : finrank ℂ r.simult ≤ 13)
    (free : FreeRow r.y b) (hb : B ∈ r.onPlane b) (hc : C ∈ r.onPlane b)
    (f : LinearPencil.Free (r.shot b B) (r.shot b C)) (p : r.family b B = 0) :
    finrank ℂ (joint r b B C) +
      finrank ℂ ((r.thin b).map (visiblePart r (batch r B C))) ≤ 9 := by
  let D := joint r b B C
  let L := visiblePart r (batch r B C)
  have m : finrank ℂ r.simult ≤ 14 := sm.trans (by decide)
  have sub : D ⊓ r.realWords ≤ r.thin b := by
    rintro w ⟨hd,hr⟩
    obtain ⟨_,⟨u,rfl⟩,_,⟨v,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hd
    have t : r.shot b B u ∈ r.realWords :=
      ⟨_,(physical_at p u).1,(physical_at p u).2⟩
    have k := (r.realWords.add_mem_iff_right t).mp hr
    exact (r.thin b).add_mem (r.shot_thin g m hb f.left u t) (r.shot_thin g m hc f.right v k)
  have s : D ⊔ r.realWords ≤ r.simult :=
    sup_le (sup_le (r.shot_simult g hb) (r.shot_simult g hc)) r.real_sub
  have a := (Submodule.finrank_mono s).trans sm
  have k : D ⊓ r.realWords ≤ r.thin b ⊓ LinearMap.ker L :=
    le_inf sub (inf_le_left.trans silenced)
  have v := Submodule.finrank_mono k
  have w := Twv.balance (r.thin b) L
  rw [r.dim_thin free] at w
  have d := Submodule.finrank_sup_add_finrank_inf_eq D r.realWords
  rw [r.dim_real] at d
  change finrank ℂ D + finrank ℂ ((r.thin b).map L) ≤ 9
  omega

end Rank41.Minor

#print axioms Rank41.Minor.price_and_size
