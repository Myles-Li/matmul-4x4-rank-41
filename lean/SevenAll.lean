import SevenTwenty

/-! # The twenty tests suffice on arbitrary vectors -/

noncomputable section
namespace Rank41.Seven
open Module Matrix Rank41.Incidence Rank41.Radial
open Pencil Restriction Twv

variable {C : Submodule ℂ (End ℂ V)} {y : V}

theorem all_axes (g : Net C y) {Q : reciprocal C} (h : Q ∈ admissible C)
    (a b c d : Fin 4) : Match Q (axis a) (axis b) (axis c) (axis d) := by
  have u (i j : Fin 4) (p : i < j) (b c : Fin 4) :
      Match Q (axis i) (axis b) (axis c) (axis j) := by
    rcases lt_trichotomy b c with m|rfl|m
    · exact matched g h ⟨(i,j),p⟩ ⟨(b,c),m⟩
    · exact rfl
    exact switch_mid (matched g h ⟨(i,j),p⟩ ⟨(c,b),m⟩)
  rcases lt_trichotomy a d with l|rfl|l
  · exact u a d l b c
  · exact same_edge g _ _ _ _
  exact switch_edge g (u d a l b c)

theorem on_basis {X : Type} [AddCommMonoid X] [Module ℂ X] {f q : V →ₗ[ℂ] X}
    (h : ∀ i, f (axis i) = q (axis i)) (v : V) : f v = q v := by
  rw [← coord_sum v,map_sum,map_sum]
  exact Finset.sum_congr rfl (fun i _ => by rw [map_smul,map_smul,show f (Pi.single i 1) = q (Pi.single i 1) from h i])

theorem third_flip (g : Net C y) {Q : reciprocal C} (h : Q ∈ admissible C)
    (a b c : V) : fourth C Q a b c = fourth C Q a c b := by
  let q := fourth C Q
  refine on_basis (f := (q.flip b).flip c) (q := (q.flip c).flip b) (fun i => ?_) a
  refine on_basis (f := (q (axis i)).flip c) (q := q (axis i) c) (fun j => ?_) b
  refine on_basis (f := q (axis i) (axis j)) (q := (q (axis i)).flip (axis j)) (fun k => ?_) c
  funext l
  have v := all_axes g h i j k l
  simp only [Match,value,axis,single_dotProduct,one_mul] at v
  exact v

theorem fourth_cubic (g : Net C y) {Q : reciprocal C} (h : Q ∈ admissible C) (a : V) :
    fourth C Q a ∈ cubic C :=
  ⟨fun b => (Q.val (slot C a b)).property,third_flip g h a⟩

theorem fourth_swap (g : Net C y) (Q : reciprocal C) (a b : V) :
    fourth C Q a b = fourth C Q b a := by rw [fourth_at,fourth_at,slot_eq g a b]

end Rank41.Seven

#print axioms Rank41.Seven.fourth_cubic
