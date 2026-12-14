import ExtnTrack
import CauConic

/-! # The Cauchy chain for a projected space -/

noncomputable section
namespace Rank41.Extn
open Module Matrix Rank41.Incidence Radial Motion Pencil Filter
variable {n : ℕ} (r : Radial n)

theorem one_increase {X Y : Type}
    [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y] [FiniteDimensional ℂ Y]
    (U : Submodule ℂ X) (f : X →ₗ[ℂ] Y) (W : Submodule ℂ Y) (l : X →ₗ[ℂ] ℂ)
    (m : ∀ x ∈ U, l x = 0 → f x ∈ W) :
    finrank ℂ ↥(U.map f ⊔ W) ≤ finrank ℂ W + 1 := by
  by_cases all : ∀ x ∈ U, l x = 0
  · have s : U.map f ≤ W := by rintro _ ⟨x,hx,rfl⟩; exact m _ hx (all _ hx)
    rw [sup_eq_right.mpr s]; omega
  push Not at all
  obtain ⟨x,hx,nx⟩ := all
  have sub : U.map f ⊔ W ≤ W ⊔ line (f x) := by
    apply sup_le _ le_sup_left
    rintro _ ⟨y,hy,rfl⟩
    let c := l y / l x
    have t := m _ (U.sub_mem hy (U.smul_mem c hx))
      (by rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ nx,sub_self])
    rw [map_sub,map_smul] at t
    exact Submodule.mem_sup.mpr ⟨_,t,_,Submodule.mem_span_singleton.mpr ⟨c,rfl⟩,sub_add_cancel _ _⟩
  exact (Submodule.finrank_mono sub).trans ((W.finrank_add_le_finrank_add_finrank _).trans
    (Nat.add_le_add le_rfl (line_le _)))

variable {r} {b : V}

namespace Track

variable (k : Track r b)

def D : Module.End ℂ (Words n) := LinearMap.mulLeft ℂ k.t

def chainInput (X : Submodule ℂ T) (W : Submodule ℂ (Words n)) :=
  ∀ᶠ h : ℂ in cofinite,
    finrank ℂ ↥(X.map k.code ⊔ (W.map k.scaled).map (k.D - h • LinearMap.id)) ≤
      finrank ℂ (W.map k.scaled) + 1

theorem input (X : Submodule ℂ T) (W : Submodule ℂ (Words n))
    (s : ∀ x ∈ X, ∀ u, diagonal (reads r b) u x ∈ r.thin b → diagonal (reads r b) u x ∈ W) :
    k.chainInput X W := by
  apply shift_rank k.D
  apply k.slopes.mono
  rintro h ⟨z,_,c,_,e⟩
  refine (one_increase _ _ _ z.s.l ?_).trans
    (Nat.add_le_add (Submodule.finrank_map_le _ _) le_rfl)
  intro x hx z0
  exact ⟨_,⟨_,W.smul_mem c (s _ hx _ (z.thin k.good z0)),rfl⟩,(k.convert e x).symm⟩

theorem outside (w : Words n) (m : w ∈ r.thin b) {i} (h : i ∉ visible (r.thin b)) :
    w i = 0 := not_ne_iff.mp fun ne => h ⟨_,m,ne⟩

def W₀ := r.thin b ⊓ mask k.J

theorem partial_input : k.chainInput k.S k.W₀ := by
  apply k.input
  intro x hx u h
  refine ⟨h,?_⟩
  intro i hi
  by_cases j : i ∈ visible (r.thin b)
  · rw [diagonal_apply,k.no_read j hi hx,mul_zero]
  exact outside _ h j

theorem whole_input : k.chainInput ⊤ (r.thin b) := k.input _ _ fun _ _ _ h => h

theorem no_group : Cauchy.Free k.D ((r.thin b).map k.scaled) := by
  apply Cauchy.of_groups
  rintro h _ ⟨w,hw,rfl⟩ e
  by_contra nz
  have nw : w ≠ 0 := fun t => nz (by rw [t,map_zero])
  let x := k.m.L e₁ - h • k.m.P e₁
  have s : x ∈ k.S := k.S.sub_mem (Submodule.mem_sup_right ⟨_,rfl⟩)
    (k.S.smul_mem _ (Submodule.mem_sup_left ⟨_,rfl⟩))
  have z : x = 0 := by
    apply physical_test k.good.cov k.good.normal hw.1 nw
    intro i
    by_cases d : i ∈ visible (r.thin b)
    · by_cases j : i ∈ k.J
      · by_cases t : k.t i = h
        · unfold x
          rw [map_sub,map_smul,smul_eq_mul,k.ratio d,t,sub_self,zero_mul]
        have q := e i t
        rw [k.scaled_in j] at q
        rw [(mul_eq_zero.mp q).resolve_left (inv_ne_zero (k.nz j)),mul_zero]
      rw [k.no_read d j s,zero_mul]
    rw [outside w hw d,mul_zero]
  have q := k.m.free.apart h e₁ (sub_eq_zero.mp z)
  exact one_ne_zero (congrArg Prod.fst q : (1:ℂ) = 0)

end Track
end Rank41.Extn

#print axioms Rank41.Extn.Track.no_group
