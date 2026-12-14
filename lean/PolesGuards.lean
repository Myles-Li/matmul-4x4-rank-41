import PolesWall

/-! # A finite family of row restrictions to exclude -/

noncomputable section
namespace Rank41.Poles
open Module Matrix Rank41.Incidence Radial Motion Extn
variable {n : ℕ} {r : Radial n}


open Pencil Restriction
open scoped Classical

def kills (L : LabelRead) (v : V) : Submodule ℂ V where
  carrier := {z | ∀ w : V, v ⬝ᵥ w = 0 → L (vecMulVec z w) = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy w hw
    rw [add_vecMulVec,map_add,hx w hw,hy w hw,add_zero]
  smul_mem' := by
    intro c x hx w hw
    rw [smul_vecMulVec,map_smul,hx w hw,smul_zero]

abbrev Guard (n : ℕ) := Finset (Fin n) × Fin n

def guards (F : Square ℂ (Fin n)) (i : Guard n) :=
  kills (F.right i.2) (rowChoice F i.1)

def walls (F : Square ℂ (Fin n)) (i : Guard n) := ann (guards F i)

def RowsOpen (F : Square ℂ (Fin n)) (z : V) := Outside (guards F) z

theorem can_avoid (h : Outside (walls r.F) r.y) (i : Guard n)
    (e : guards r.F i ≠ ⊤) : ¬ perp r.y ≤ guards r.F i := by
  let D := guards r.F i
  intro k
  have l := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr e)
  rw [finrank_top,dimV] at l
  have a : perp r.y = D := Submodule.eq_of_le_of_finrank_le k
    ((Nat.le_of_lt_succ l).trans (perp_dim r.g.toFrame.right_ne).ge)
  have m : r.y ∈ walls r.F i := ann_iff.mpr fun x hx =>
    show r.y ⬝ᵥ x = 0 from a.ge hx
  have d := ann_dim D
  have j : ann D = ⊤ := h i m
  rw [j,finrank_top,dimV,← a,perp_dim r.g.toFrame.right_ne] at d
  contradiction

theorem new_family (g : r.Covered) (sm : finrank ℂ r.simult = 12)
    (size : n ≤ 40) (p : ¬r.HasPair) (large : finrank ℂ (actual r) < finrank ℂ r.pairSpace)
    (h : initial r.F r.y) (away : Outside (walls r.F) r.y) :
    ∃ f : Family r, RowsOpen r.F f.z := by
  let J := {i : Guard n // guards r.F i ≠ ⊤}
  obtain ⟨f,k⟩ := family_exists size g sm p large h (fun i : J => guards r.F i.val)
    (fun i => can_avoid away i.val i.property)
  exact ⟨f,fun i m => by_contradiction fun e => k ⟨i,e⟩ m⟩

def Along (L : LabelRead) (v : V) := ∀ x w : V, v ⬝ᵥ w = 0 →
  L (vecMulVec x w) = 0

theorem Contact.fixed {u : r.pairSpace} {b z : V} (p : Contact r b u)
    (m : hasRow r.F (hidden r u) (rowChoice r.F (hidden r u)))
    (o : RowsOpen r.F z) (k : z ∈ domain r.y b)
    {i : Fin n} (hi : i ∈ hidden r u) (ai : i ∉ r.I) :
    Along (r.F.right i) (rowChoice r.F (hidden r u)) := by
  let j := (hidden r u,i)
  have a : z ∈ guards r.F j := fun w hw => p.invisible m k hw hi ai
  exact fun x => show x ∈ guards r.F j from (o j a).symm ▸ Submodule.mem_top

end Rank41.Poles

#print axioms Rank41.Poles.new_family
#print axioms Rank41.Poles.Contact.fixed

