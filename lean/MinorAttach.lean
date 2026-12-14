import MinorPartner

/-! # Bounding proportional coefficients with an auxiliary zero term -/

noncomputable section
namespace Rank41.Minor
open Module Matrix Rank41.Incidence

open Radial Motion Filter

open Pencil Restriction CoefficientRankSum RectangularCompletion
variable {F : Square ℂ (Fin 40)} {D : Submodule ℂ V} {s : Finset (Fin 40)} {z y : V}


def attach (F : Square ℂ (Fin 40)) (C : Mat4) : Square ℂ (Fin 41) where
  left := Fin.cases (pairing C) F.left
  right := Fin.cases 0 F.right
  output := Fin.cases 0 F.output

theorem correct_attach (h : Correct F) (C : Mat4) : Correct (attach F C) := by
  intro A B
  simpa [Formula.eval,Fin.sum_univ_succ,attach] using h A B

theorem limit (G : Square ℂ (Fin 41)) (h : Correct G)
    {i j : Fin 41} (r : Eligible (entries (G.left i)) (entries (G.left j)))
    {t : Finset (Fin 41)} (k : ∀ a ∈ t, ∀ M, G.left i M = 0 → G.left j M = 0 →
      G.left a M = 0) : t.card ≤ 6 := by
  obtain ⟨A,N,p,hn,s⟩ := nice_pair (U := G.left i) (W := G.left j) r
  obtain ⟨x,y,fr⟩ := nice_chart p
  obtain ⟨_,_,g₀⟩ := maximize_chart G fr
  obtain ⟨u,v,g,free⟩ := g₀.free
  have q := g.toChart.transfer s
  obtain ⟨d,e,c,f⟩ := q.frame
  have all (M) (a : G.left i M = 0) (b : G.left j M = 0) : Respects G (vecMulVec u v) M := by
    obtain ⟨a',b'⟩ := (s M).mpr ⟨a,b⟩
    exact g.covers p.high hn M a' b'
  have gp : GeneralPoint G i j u v d e c := ⟨f,g.detects,fun _ _ => all _⟩
  obtain ⟨z,l,P⟩ := Pure.choose gp.toFrame
  obtain ⟨w,yw⟩ := normalized_dot gp.toFrame.right_ne
  let a : Radial 41 := ⟨G,h,i,j,u,v,d,e,c,gp,z,l,P,w,yw,active_output h gp q.row⟩
  have count := at_least_35 a ⟨q.row,all,free⟩
  have sub : t ⊆ a.I := fun d hd => (mem_zeros _ _).mpr (k d hd _ f.ax f.nx)
  have b := Finset.card_le_card sub
  omega

theorem repeats (h : Correct F) {i : Fin 40}
    (high : 2 ≤ (entries (F.left i)).rank)
    (m : ∀ j ∈ s, ∃ c : ℂ, F.left j = c • F.left i) : s.card ≤ 5 := by
  obtain ⟨C,r⟩ := partner _ high
  let G := attach F C
  have e : Eligible (entries (G.left i.succ)) (entries (G.left 0)) := by
    simpa only [G,attach,Fin.cases_succ,Fin.cases_zero,entries_pairing] using r
  let S := s.map (Fin.succEmb 40)
  have p : (insert 0 S).card ≤ 6 := by
    apply limit G (correct_attach h C) e
    intro j hj M hi hz
    rcases Finset.mem_insert.mp hj with rfl|a
    · exact hz
    obtain ⟨w,hw,rfl⟩ := Finset.mem_map.mp a
    obtain ⟨b,hb⟩ := m w hw
    change F.left w M = 0
    rw [hb,LinearMap.smul_apply,show F.left i M = 0 from hi,smul_zero]
  have zero : 0 ∉ S := by simp [S]
  rw [Finset.card_insert_of_notMem zero,Finset.card_map] at p
  omega

end Rank41.Minor

#print axioms Rank41.Minor.repeats
