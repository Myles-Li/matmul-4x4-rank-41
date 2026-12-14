import FixedColumnMask

/-! # Two independent supported rows forced by a moving singular transfer -/

noncomputable section
namespace Rank41.Radial
open Module Matrix Rank41.Incidence
variable {n : ℕ} (r : Radial n)

open Restriction Pencil


open Motion

variable {b c : V} {W C : r.pairSpace} {z : perp r.y} {u : V}

theorem three_normals_kill (nb : FreeRow r.y b) (nc : normalPair r.y b c)
    (nz : z ≠ 0) (bz : b ⬝ᵥ z.val = 0) (cz : c ⬝ᵥ z.val = 0)
    (h : r.family b W = 0) (e : r.family c W = 0) {d : V} (dz : d ⬝ᵥ z.val = 0) :
    r.family d W = 0 := by
  let U := LinearMap.ker ((LinearMap.applyₗ W).comp r.family)
  have k : perp z.val ≤ U := by
    rw [← normal_triple r.g.toFrame.right_ne nb nc _ nz bz cz]
    exact sup_le (sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr (r.family_y W))
      ((Submodule.span_singleton_le_iff_mem _ _).mpr h))
      ((Submodule.span_singleton_le_iff_mem _ _).mpr e)
  exact k (show d ∈ perp z.val from (dotProduct_comm _ _).trans dz)

theorem family_physical {t : V} (h : r.family t W = 0) (a : V) :
    send r.F (r.surface t a) W.val ∈ r.realWords :=
  (Submodule.Quotient.mk_eq_zero _).mp (LinearMap.congr_fun h a)

theorem singular_motion (P : r.Projection) (g : r.Covered) (o : r.Regular)
    (size : n ≤ 40) (ncx : r.NoCross)
    (nb : FreeRow r.y b) (nw : W ≠ 0) (h : r.family b W = 0)
    (bad : ¬ Function.Injective (r.shot b W)) : normalSpace r.y b ∈ r.forbidden := by
  by_contra outside
  obtain ⟨d,nd,pr,C,s,t⟩ := r.outside_forbidden nb (r.family_y W) h outside
  obtain ⟨z,nz,bz,dz,l,k⟩ := r.shared_line g nb nd pr nw bad
  obtain ⟨u,v,x,y,slot⟩ := k W le_rfl
  have nu : u ≠ 0 := fun u0 => nw (Subtype.ext (by rw [x,u0,vecMulVec_zero]; rfl))
  have sub : r.darkLive W.val ⊆ r.darkLive C.val := fun i hi => ⟨s _ hi.1,hi.2⟩
  obtain ⟨w,a,q,_,j⟩ := k C sub
  have nj : w ∉ ray u := by
    intro m
    obtain ⟨c,e⟩ := Submodule.mem_span_singleton.mp m
    have eq : C = c • W := by
      apply Subtype.ext
      rw [Submodule.coe_smul,x,q,← e,vecMulVec_smul]
    rw [eq,map_smul,h,smul_zero] at t
    have al : r.Aligned z u v := by rw [Aligned,← x,← y,r.mate_eq]
    have z' : (⊥ : Submodule ℂ V) = ⊤ := by
      apply P.slice_full o size g nz nu al
      intro e m p
      apply (P.slice_zero g al m _).mpr
      rw [← x]
      exact r.family_physical (r.three_normals_kill nb nd nz bz dz h t m) p
    exact bot_ne_top z'
  have limit := r.small_ground o nz nu x slot l
  apply ncx nz nu nj slot j limit
  have ss : r.missing z u ⊆ r.missing z w := by
    intro i hi
    rw [r.missing_iff,← q]
    exact sub (by rw [r.missing_iff,← x] at hi; exact hi)
  rw [Finset.inter_eq_left.mpr ss]

end Rank41.Radial

#print axioms Rank41.Radial.singular_motion
