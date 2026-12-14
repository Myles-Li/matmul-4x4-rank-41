import TwvClosed

/-! # Scalar projections and their symmetric tensor images -/

noncomputable section
namespace Rank41.Twv
open Module Matrix Rank41.Incidence Rank41.Radial
variable {n : ℕ} {r : Radial n}


abbrev TestForm := Bil →ₗ[ℂ] ℂ

def signal (n : ℕ) (f : TestForm) : Datum n →ₗ[ℂ] V :=
  LinearMap.pi fun i : Fin 4 => f.comp (pulse n (Pi.single i 1))

theorem signal_dot (f : TestForm) (s : Datum n) (c : V) :
    c ⬝ᵥ signal n f s = f (pulse n c s) := by
  change ∑ i : Fin 4, c i * f (pulse n (Pi.single i 1) s) = _
  conv_rhs => rw [← coord_sum c,map_sum,LinearMap.sum_apply,map_sum]
  simp only [map_smul,LinearMap.smul_apply,smul_eq_mul]

def shape (n : ℕ) (f : TestForm) : Tensor n →ₗ[ℂ] End ℂ V where
  toFun T := (signal n f).comp T
  map_add' := fun T U => by
    apply LinearMap.ext
    intro c
    simp only [LinearMap.comp_apply,LinearMap.add_apply,map_add]
  map_smul' := fun a T => by
    apply LinearMap.ext
    intro c
    simp only [LinearMap.comp_apply,LinearMap.smul_apply,map_smul,RingHom.id_apply]

theorem shape_eq (f : TestForm) (T : Tensor n) (c : V) :
    shape n f T c = signal n f (T c) := rfl

def Sym (C : End ℂ V) := ∀ c d, c ⬝ᵥ C d = d ⬝ᵥ C c

theorem symmetric {F : Square ℂ (Fin n)} {i j : Fin n}
    {T : Tensor n} (f : TestForm) (h : Compatible F i j T) : Sym (shape n f T) := by
  intro c d
  rw [shape_eq,shape_eq,signal_dot,signal_dot,h.switch]

def Separates (G : Submodule ℂ Bil) (f : TestForm) : Prop :=
  ∀ w ∈ G, f w = 0 → w = 0

theorem test_exists {G : Submodule ℂ Bil} (d : finrank ℂ G = 1) :
    ∃ f, Separates G f := by
  let _ := Module.addCommMonoidToAddCommGroup ℂ (M := Bil)
  obtain ⟨w,hw,nw⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show G ≠ ⊥ from fun e => by rw [e,finrank_bot] at d; contradiction)
  obtain ⟨f,nf,_⟩ := Submodule.exists_le_ker_of_notMem
    (show w ∉ (⊥ : Submodule ℂ Bil) from nw)
  refine ⟨f,?_⟩
  intro v hv z
  obtain ⟨a,rfl⟩ := line_scale d hw nw hv
  rw [map_smul] at z
  rw [(smul_eq_zero.mp z).resolve_right nf,zero_smul]

end Rank41.Twv

#print axioms Rank41.Twv.signal_dot
#print axioms Rank41.Twv.symmetric
#print axioms Rank41.Twv.test_exists
