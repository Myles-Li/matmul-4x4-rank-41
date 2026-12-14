import ExtraAway

/-! # The full quadratic space on the combined support -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter

variable {n : ℕ} {r : Radial n} {b : V} {B : r.pairSpace} {w : Words n}


namespace Split
variable (s : Split r) {Q : Quad}

theorem contraction (g : r.Covered) (h : s.Ready) (good : FreeAt r b)
    (reg : s.K b ≠ 0 ∨ s.K = 0) (m : B ∈ r.onPlane b)
    (travel : Travels r b r.simult) (q : Extn.Sym Q) (fit : Extn.Fits r b B Q)
    (i : Fin 4) : s.H b B (Q (coord i)) = 0 := by
  by_cases e : B = 0
  · change s.body (send r.F _ B.val) = 0
    rw [e,Submodule.coe_zero,map_zero,map_zero]
  have nf := s.needed g good m e
  apply Matrix.vecMul_injective
  funext c
  obtain ⟨C,k,y⟩ := travel B (r.shot_simult g m) c
  have o : Extn.Fits r b C Q := fun j n => fit j (mt (k j) n)
  change vecMul c (s.H b B (Q (coord i))) = vecMul c 0
  rw [vecMul_zero]
  rcases reg with nz|zero
  · exact s.derivative g h m nf y q o (s.cost_zero g h m nf nz fit) i
  exact s.silent g m zero y q o i

theorem avoids_zero (g : r.Covered) (a : s.Away b) (fb : FreeRow r.y b)
    {t : T} (h : ∀ B ∈ r.onPlane b, s.H b B t = 0) : t = 0 := by
  have pm : r.panel b t ∈ firstDomain r := by
    constructor
    · change r.A (r.panel b t) = 0
      rw [panel_apply,surface_apply,map_add,map_add,map_smul,map_smul,r.adjust_A,
        show r.A r.X = 0 from r.g.ax,show r.A r.P = 0 from r.pure.ap]
      simp
    · change r.N (r.panel b t) = 0
      rw [panel_apply,surface_apply,map_add,map_add,map_smul,map_smul,r.adjust_N,
        show r.N r.X = 0 from r.g.nx,show r.N r.P = 0 from r.pure.np]
      simp
  have z : (⟨_,pm⟩ : firstDomain r) = 0 := by
    apply a
    intro B m
    have e := s.H_eq g m t
    rw [h B m,map_zero,zero_add] at e
    exact Submodule.mem_span_singleton.mpr ⟨_,e⟩
  exact r.panel_inj fb ((congrArg Subtype.val z).trans (map_zero _).symm)

def AllSquares (r : Radial n) (b : V) :=
  ∀ Q : Quad, Extn.Sym Q → (∀ B ∈ r.onPlane b, Extn.Fits r b B Q) → Q = 0

theorem independent (g : r.Covered) (h : s.Ready) (good : FreeAt r b)
    (reg : s.K b ≠ 0 ∨ s.K = 0) (a : s.Away b) (p : r.Normal b)
    (travel : Travels r b r.simult) (more : finrank ℂ r.E < finrank ℂ r.pairSpace) :
    AllSquares r b := by
  intro Q q fit
  obtain ⟨B,m,nb⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := r.slice b) more)
  apply tail_zero g p nb q (fit _ m)
  intro i
  exact s.avoids_zero g a p.1 (fun C k => s.contraction g h good reg k travel q (fit _ k) i)

end Split

end Rank41.Extra

#print axioms Rank41.Extra.Split.independent
#print axioms Rank41.Extra.Split.avoids_zero
