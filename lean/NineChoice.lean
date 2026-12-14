import NineExactly

/-! # Choosing regular data in both orientations -/

noncomputable section
namespace Rank41.Nine
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv
open CoefficientRankSum RectangularCompletion

variable {r s : Radial 40} {t : Twv.Frame r}


def good (F : Square ℂ (Fin 40)) (y : V) :=
  regularSlots F y ∧ Extn.rankChoice F y ∧ Extra.simultaneous F y ∧
    Extra.Turn.Choice F y ∧ Quint.Maximal F y ∧ Quint.Augmented F y

theorem good_choice (F : Square ℂ (Fin 40)) : Selectable (good F) :=
  (slots_open F).and ((Extn.select_rank F).and ((Extra.select_both F).and
    ((Extra.Turn.selectable F).and ((Quint.selectable F).and (Quint.augmented_selectable F)))))

def checks (F : Square ℂ (Fin 40)) :=
  Sum.elim (Poles.walls F) (Sum.elim (Minor.walls F) (Sum.elim (Extra.flatWall F)
    (Sum.elim (Extra.fillWall F) (Sum.elim (Quint.outputWalls F)
      (Sum.elim (Quint.tripleWalls F) (axisWalls F))))))

structure Ready (r : Radial 40) : Prop where
  chosen : r.Selected
  bound : finrank ℂ r.simult ≤ 15
  reg : good r.F r.y
  tests : Outside (checks r.F) r.y

theorem Ready.plane (o : Ready r) : Outside (Poles.walls r.F) r.y :=
  fun i => o.tests (.inl i)

theorem Ready.reduce (m : r.Twin s) (b : r.BroadColumns) (o : Ready r) (u : Ready s) :
    ∃ t, Case r s t := by
  obtain ⟨v,g,k,l,p,q⟩ := o.reg
  have a : r.FinalChart s := ⟨⟨m,o.chosen,u.chosen,b,o.bound,u.bound⟩,v,o.plane⟩
  have d : r.Twelve := by
    cases a.reduce g with
    | five d x y j z w => exact .five d x y j z w
    | middle d x y j z w e => exact .middle d x y j z w e
    | thirteen d _ _ j _ z =>
      exact (Extra.no_thirteen a d (Nat.lt_of_succ_le j.ge) z
        (fun i => o.tests (.inr (.inl i)))
        (fun i => o.tests (.inr (.inr (.inl i))))
        (fun i => o.tests (.inr (.inr (.inr (.inl i))))) g k l).elim
  cases d.last a with
  | five d x y j z w =>
    exact (Quint.Case.impossible ⟨a,d,x,y,j,z,w⟩ p q
      (fun i => o.tests (.inr (.inr (.inr (.inr (.inl i))))))
      (fun i => o.tests (.inr (.inr (.inr (.inr (.inr (.inl i)))))))).elim
  | four _ _ j _ _ t h x =>
    obtain ⟨f,n,z,y⟩ := Ten.only_nine a j h x
    exact ⟨t,a,j,h,f,n,z,y⟩

theorem Ready.narrow (m : r.Mirror s) (o : Ready r) (u : Ready s) (t : Twv.Frame r)
    (k : finrank ℂ (LinearMap.ker t.res) = 3) : ¬s.BroadColumns := by
  intro b
  have v := m.reverse.visible b (fun i =>
    u.tests (.inr (.inr (.inr (.inr (.inr (.inr i)))))))
  obtain ⟨_,a⟩ := Ready.reduce ⟨m.reverse,v.exists⟩ b u o
  exact (by decide : ¬ 5 ≤ 4) ((five m t k).trans a.four.le)

end Rank41.Nine

#print axioms Rank41.Nine.Ready.reduce
#print axioms Rank41.Nine.Ready.narrow
