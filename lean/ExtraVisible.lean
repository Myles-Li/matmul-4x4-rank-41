import ExtraRestrict

/-! # A nine-dimensional ambient space and the effect of a missing exceptional word -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter

open Poles
variable {r : Radial 40} {s : Split r} {b : V} {B : r.pairSpace} {J : Finset (Fin 40)}


open Minor
variable {C : r.pairSpace}

theorem show_reads (live : Disjoint r.I J) (a : V) (h : a ∈ domain r.y b) :
    LinearMap.range (Cub.reads r.F J a) ≤
      (r.thin b).map (visiblePart r J) := by
  rintro _ ⟨v,rfl⟩
  have e : r.y ⬝ᵥ a = 0 := h.1
  have p : b ⬝ᵥ a = 0 := h.2
  refine ⟨send r.F r.X (vecMulVec a v),?_,?_⟩
  · refine ⟨⟨_,by change vecMul r.y (vecMulVec a v) = 0; rw [vecMul_vecMulVec,e,zero_smul],rfl⟩,?_⟩
    change vecMul b (r.splitWord (send r.F r.X (vecMulVec a v))) = 0
    rw [r.splitWord_eq,vecMul_vecMulVec,p,zero_smul]
  funext i
  by_cases m : i ∈ J
  · have live := r.active_nonzero i (Finset.disjoint_right.mp live m)
    rw [test_eq m]
    simp only [visiblePart,LinearMap.pi_apply,if_pos m,LinearMap.smul_apply,LinearMap.proj_apply,
      smul_eq_mul,send_apply,inv_mul_cancel_left₀ live]
  simp [visiblePart,Cub.reads,maskRows,m]

theorem missed_sub (sub : J ⊆ batch r B C) : joint r b B C ≤ LinearMap.ker (visiblePart r J) := by
  intro w m
  obtain ⟨_,⟨x,rfl⟩,_,⟨y,rfl⟩,rfl⟩ := Submodule.mem_sup.mp m
  apply LinearMap.mem_ker.mpr
  funext i
  by_cases h : i ∈ J
  · obtain ⟨l,k⟩ := Finset.mem_inter.mp (sub h)
    simp [visiblePart,h,shot_apply,send_apply,(missed_iff.mp l).1,(missed_iff.mp k).1]
  simp [visiblePart,h]


theorem live_sub (sub : J ⊆ batch r B C) : Disjoint r.I J :=
  Finset.disjoint_left.mpr (fun _ h k => (missed_iff.mp (Finset.mem_inter.mp (sub k)).1).2 h)

theorem cap (a : Trial r s) (free : FreeRow r.y b) (m : B ∈ r.onPlane b)
    (k : C ∈ r.onPlane b) (sub : J ⊆ batch r B C) :
    let Y := joint r b B C
    let q := finrank ℂ ((r.thin b).map (visiblePart r J))
    finrank ℂ Y + q ≤ 9 ∧
      (Disjoint s.block J → s.k ∉ Y → finrank ℂ Y + q ≤ 8) := by
  let Y := joint r b B C
  let Z := s.packet b
  let L := visiblePart r J
  have u : Y ≤ Z := sup_le (s.thin_sum a.g.cov a.ready m) (s.thin_sum a.g.cov a.ready k)
  have y : Y ≤ Z ⊓ LinearMap.ker L := le_inf u (missed_sub sub)
  have z : finrank ℂ Z ≤ 8 + 1 := ((r.thin b).finrank_add_le_finrank_add_finrank _).trans
    (Nat.add_le_add (r.dim_thin free).le (line_le _))
  have w := Twv.balance Z L
  have x : finrank ℂ ((r.thin b).map L) ≤ finrank ℂ (Z.map L) :=
    Submodule.finrank_mono (Submodule.map_mono (show r.thin b ≤ Z from le_sup_left))
  have v := Submodule.finrank_mono y
  dsimp only
  constructor
  · exact (Nat.add_le_add v x).trans ((Nat.add_comm _ _).le.trans (w.le.trans z))
  intro d n
  have j : s.k ∈ Z ⊓ LinearMap.ker L := by
    refine ⟨Submodule.mem_sup_right (Submodule.mem_span_singleton_self _),LinearMap.mem_ker.mpr ?_⟩
    funext i
    by_cases hi : i ∈ J
    · have e := not_ne_iff.mp (mt (s.in_block i).mpr (Finset.disjoint_right.mp d hi))
      simp [L,visiblePart,hi,e]
    simp [L,visiblePart,hi]
  have l := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne y (fun e => n (e.ge j)))
  exact (show ∀ u x m t : ℕ, u < m → x ≤ t → t+m ≤ 9 → u+x ≤ 8 by intros; omega)
    _ _ _ _ l x (w.le.trans z)

end Rank41.Extra

#print axioms Rank41.Extra.cap
