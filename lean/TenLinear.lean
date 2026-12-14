import TenLarge

/-! # Coordinates on the dual of pairs of linear forms -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r}


def lineForms : V × V →ₗ[ℂ] binary 1 where
  toFun x := ⟨(letter x.1,letter x.2),letter_mem _,letter_mem _⟩
  map_add' _ _ := Subtype.ext (Prod.ext (map_add letter _ _) (map_add letter _ _))
  map_smul' _ _ := Subtype.ext (Prod.ext (map_smul letter _ _) (map_smul letter _ _))

theorem line_onto : Function.Surjective lineForms := by
  intro x
  obtain ⟨a,ha⟩ := letter_bij.ge x.property.1
  obtain ⟨b,hb⟩ := letter_bij.ge x.property.2
  exact ⟨(a,b),Subtype.ext (Prod.ext ha hb)⟩

def direction (s : Two) : V →ₗ[ℂ] binary 1 :=
  lineForms.comp ((s.1 • LinearMap.id).prod (s.2 • LinearMap.id))

def vector (s : Two) : FormsDual 1 →ₗ[ℂ] V :=
  LinearMap.pi fun i => LinearMap.applyₗ (direction s (Pi.single i 1))

theorem vector_dot (s : Two) (w : FormsDual 1) (a : V) :
    a ⬝ᵥ vector s w = w (direction s a) := by
  change ∑ i : Fin 4, a i * w (direction s (Pi.single i 1)) = _
  conv_rhs => rw [← coord_sum a,map_sum,map_sum]
  simp only [map_smul,smul_eq_mul]

abbrev e₀ : Two := (1,0)
abbrev e₁ : Two := (0,1)

theorem pair_at (w : FormsDual 1) (a b : V) :
    w (lineForms (a,b)) = a ⬝ᵥ vector e₀ w + b ⬝ᵥ vector e₁ w := by
  rw [vector_dot,vector_dot,← map_add]
  congr 1
  simp [direction,← map_add]

def vectors : FormsDual 1 →ₗ[ℂ] V × V := (vector e₀).prod (vector e₁)

theorem vectors_bij : Function.Bijective vectors := by
  have i : Function.Injective vectors := by
    apply (injective_iff_map_eq_zero _).mpr
    intro w h
    have a : vector e₀ w = 0 := congrArg Prod.fst h
    have b : vector e₁ w = 0 := congrArg Prod.snd h
    apply LinearMap.ext
    intro x
    obtain ⟨⟨u,v⟩,rfl⟩ := line_onto x
    rw [pair_at,a,b,dotProduct_zero,dotProduct_zero,add_zero]
    rfl
  refine ⟨i,LinearMap.range_eq_top.mp (Submodule.eq_of_le_of_finrank_le le_top ?_)⟩
  rw [finrank_top,finrank_prod,dimV,LinearMap.finrank_range_of_inj i,
    Subspace.dual_finrank_eq,dim_binary]
  decide

end Rank41.Ten

#print axioms Rank41.Ten.pair_at
#print axioms Rank41.Ten.vectors_bij
