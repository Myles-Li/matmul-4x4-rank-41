import PolesJump

/-! # No jump at a parameter admitting all normal derivatives -/

noncomputable section
namespace Rank41.Poles
open Module Matrix Rank41.Incidence Radial Motion Extn
variable {n : ℕ} {r : Radial n}


open Pencil
variable {b : V} {B C u : r.pairSpace}

theorem entire_inj (h : Entire r b) (f : FreeRow r.y b) : r.goodShots b := by
  intro B hb nb
  apply (injective_iff_map_eq_zero _).mpr
  intro x e
  have m : r.panel b x ∈ firstDomain r := by
    rw [firstDomain,Submodule.mem_inf]
    constructor
    · rw [LinearMap.mem_ker,panel_apply,surface_apply,map_add,map_add,map_smul,map_smul,
        adjust_A,show r.A r.X = 0 from r.g.ax,show r.A r.P = 0 from r.pure.ap]
      simp
    · rw [LinearMap.mem_ker,panel_apply,surface_apply,map_add,map_add,map_smul,map_smul,
        adjust_N,show r.N r.X = 0 from r.g.nx,show r.N r.P = 0 from r.pure.np]
      simp
  by_contra nx
  apply h ⟨_,m⟩ _ B nb hb e
  intro k
  exact nx (r.panel_inj f ((congrArg Subtype.val k).trans (map_zero _).symm))

theorem no_jump (size : n ≤ 40) {z : V} (sharp : Sharp r.F z)
    (yz : r.y ⬝ᵥ z = 0) (bz : b ⬝ᵥ z = 0) (g : r.Covered)
    (sm : finrank ℂ r.simult = 12) (f : FreeRow r.y b) (h : Entire r b)
    (m : u ∈ r.onPlane b) (nu : u ≠ 0)
    (t : ∀ c, ∃ v, r.slice b v + r.slice c u = 0) :
    finrank ℂ (r.onPlane b) = 1 := by
  have one := Submodule.finrank_mono
    ((Submodule.span_singleton_le_iff_mem _ _).mpr m)
  rw [finrank_span_singleton nu] at one
  by_contra ne
  obtain ⟨B,hb,nb,s⟩ := r.full_pattern _ one
  obtain ⟨W,hw,w⟩ : ∃ W ∈ r.onPlane b, W ∉ Submodule.span ℂ {B} := by
    by_contra! bad
    have l : r.onPlane b ≤ Submodule.span ℂ {B} := fun x hx => bad _ hx
    have d := Submodule.finrank_mono l
    rw [finrank_span_singleton nb] at d
    exact ne (le_antisymm d one)
  have nw : W ≠ 0 := fun e => w (e ▸ Submodule.zero_mem _)
  have ip := entire_inj h f
  apply no_double size sharp yz bz sm (Contact.of_twelve g sm f m nu (ip _ m nu)) t
    (B := B) (C := W)
  refine ⟨Contact.of_twelve g sm f hb nb (ip _ hb nb),Contact.of_twelve g sm f hw nw (ip _ hw nw),s W hw,?_⟩
  intro c
  have n : W - c • B ≠ 0 :=
    fun e => w (Submodule.mem_span_singleton.mpr ⟨c,(sub_eq_zero.mp e).symm⟩)
  have a := ip _ ((r.onPlane b).sub_mem hw ((r.onPlane b).smul_mem c hb)) n
  have e : r.shot b (W - c • B) = r.shot b W - c • r.shot b B := by
    apply LinearMap.ext
    intro x
    change send r.F (r.panel b x) (W.val - c • B.val) =
      send r.F (r.panel b x) W.val - c • send r.F (r.panel b x) B.val
    rw [map_sub,map_smul]
  exact e ▸ a

end Rank41.Poles

#print axioms Rank41.Poles.entire_inj
#print axioms Rank41.Poles.no_jump
