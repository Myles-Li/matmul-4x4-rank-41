import ExtraInclusion

/-! # Every solution descends to the original panel -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter

open Poles
variable {r : Radial 40} {s : Split r} {b : V} {B : r.pairSpace} {J : Finset (Fin 40)}


open Minor
namespace Turn

variable {F : Square ℂ (Fin 40)} {k : Key} {y : V} {Q : Tensor}

theorem test_ext {x y : U} (m : ∀ l : D, l x = l y) : x = y := by
  apply Prod.ext
  · funext i
    exact m ((LinearMap.proj i).comp (LinearMap.fst ℂ V V))
  funext i
  exact m ((LinearMap.proj i).comp (LinearMap.snd ℂ V V))

theorem Sol.support (m : Sol r.F (key s) r.y b Q) (l : D) :
    Q l ∈ LinearMap.range (inclusion r b) := by
  apply in_range
  · rw [m.sym,show Q (dual r.y b r.A) = 0 from m.left,map_zero]
  rw [m.sym,show Q (dual r.y b r.N) = 0 from m.right,map_zero]

theorem Sol.descend (m : Sol r.F (key s) r.y b Q) (p : r.Normal b) :
    ∃ Z ∈ outsideQuads s b, imageOf (inclusion r b) Z = Q := by
  obtain ⟨L,h⟩ := (inclusion r b).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (in_inj p))
  have f (l : D) : inclusion r b (L (Q l)) = Q l := by
    obtain ⟨x,a⟩ := m.support l
    rw [← a,show L (inclusion r b x) = x from LinearMap.congr_fun h x]
  have e : imageOf (inclusion r b) (imageOf L Q) = Q := by
    apply LinearMap.ext
    intro l
    rw [image_at,image_at,f]
    apply test_ext
    intro t
    rw [m.sym,LinearMap.comp_apply,LinearMap.comp_apply,f,m.sym l t]
  have sym : Extn.Sym (imageOf L Q) := fun l t => m.sym (l.comp L) (t.comp L)
  refine ⟨_,⟨panel_of_sym sym,LinearMap.mem_ker.mpr ?_⟩,e⟩
  funext i
  have g := m.outside i.val i.property
  rw [← e,image_at,← LinearMap.comp_apply,in_dual] at g
  change sumQuad (sample r b) (imageOf L Q) i.val = 0
  rw [sumQuad_apply,show sample r b i.val = (r.F.left i.val r.X)⁻¹ •
    (r.F.left i.val).comp (r.panel b) from rfl,LinearMap.smul_apply,map_smul,map_smul,
    g,smul_zero,smul_zero]

end Turn

end Rank41.Extra

#print axioms Rank41.Extra.Turn.Sol.descend
