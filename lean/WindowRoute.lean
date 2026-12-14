import RowChain
import ScreenRank

/-! # Producing the four simultaneous first slices -/

noncomputable section
namespace Rank41.Radial
open Module Matrix Rank41.Incidence
variable {n : ℕ} (r : Radial n)

open Restriction Pencil


abbrev WindowChannel := V →ₗ[ℂ] (r.Display → ℂ)

def port (h : Fin 4 → V) : r.activeSpace →ₗ[ℂ] r.WindowChannel where
  toFun w := { toFun := fun z s => pairing s.1.val (out r.F (r.mixed (h s.2) w.val z))
               map_add' := by intro x y; funext s; rw [map_add,map_add,map_add]; rfl
               map_smul' := by intro a x; funext s; rw [map_smul,map_smul,map_smul]; rfl }
  map_add' a b := by
    apply LinearMap.ext
    intro z
    funext s
    change pairing _ (out r.F (r.mixed _ (a.val + b.val) _)) = _
    rw [map_add,LinearMap.add_apply,map_add,map_add]
    rfl
  map_smul' a b := by
    apply LinearMap.ext
    intro z
    funext s
    change pairing _ (out r.F (r.mixed _ (a • b.val) _)) = _
    rw [map_smul,LinearMap.smul_apply,map_smul,map_smul]
    rfl

def nextWord : End ℂ r.activeSpace :=
  ((r.scale r.P).domRestrict r.activeSpace).codRestrict _ fun x => r.scale_kept x.property

theorem port_step {C : Mat4} (c : C ∈ r.firstPanel) (w : r.activeSpace) (a z : V) :
    pairing C (out r.F (r.mixed a (r.nextWord w).val z)) =
    pairing (r.nextTest C) (out r.F (r.mixed a w.val z)) := by
  rw [r.step_test c (r.mixed_kept w.property a z)]
  change pairing C (out r.F (r.mixed a (r.scale r.P w.val) z)) = _
  rw [r.mixed_scale]
  rfl

def blockWord (w : r.activeSpace) (i : Fin 4) : r.activeSpace :=
  ![w,r.nextWord w,r.nextWord (r.nextWord w),r.nextWord (r.nextWord (r.nextWord w))] i

theorem port_block (x : r.thirdPanel) (w : r.activeSpace) (a z : V) (i : Fin 4) :
    pairing x.val (out r.F (r.mixed a (r.blockWord w i).val z)) =
      pairing (r.window (x,i)) (out r.F (r.mixed a w.val z)) := by
  have e : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases e with rfl|rfl|rfl|rfl
  · rfl
  · exact r.port_step x.property.1.1 w a z
  · exact (r.port_step x.property.1.1 (r.nextWord w) a z).trans
      (r.port_step x.property.1.2 w a z)
  · exact (r.port_step x.property.1.1 (r.nextWord (r.nextWord w)) a z).trans
      ((r.port_step x.property.1.2 (r.nextWord w) a z).trans
        (r.port_step x.property.2.2 w a z))

theorem port_scan (g : r.Covered) {h} (p : r.RowChain h)
    {M : Mat4} (m : Respects r.F r.X M) (i : Fin 4) :
    r.port h (r.blockWord ⟨r.face M,r.face_mem m⟩ i) = scan r.window (h i) M := by
  apply LinearMap.ext
  intro z
  funext s
  obtain ⟨x,j⟩ := s
  let w : r.activeSpace := ⟨r.face M,r.face_mem m⟩
  change pairing x.val (out r.F (r.mixed (h j) (r.blockWord w i).val z)) = _
  rw [r.port_block,show w.val = r.face M from rfl,r.mixed_face,pairing_outer,
    r.window_swap g p,scan_apply]

theorem scan_link {u v : V} (e : (u,v) ∈ r.E) (g : r.Covered) (t : V) :
    scan r.window u (vecMulVec r.p t) = scan r.window v (vecMulVec r.x t) := by
  have sub (s : r.Display) : r.window s ∈ r.edgePanel := by
    obtain ⟨C,i⟩ := s
    have w : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases w with rfl|rfl|rfl|rfl
    · exact r.first_sub C.property.1.1
    · exact r.first_sub C.property.1.2
    · exact r.first_sub C.property.2.2
    · exact r.test_panel g C.property.2.2
  apply LinearMap.ext
  intro z
  funext s
  have a := (orthMat_iff _ _).mp (sub s) _ (show vecMulVec r.p u - vecMulVec r.x v ∈
    LinearMap.range r.edge from ⟨⟨(u,v),e⟩,rfl⟩)
  rw [map_sub,pairing_outer,pairing_outer,sub_eq_zero] at a
  rw [scan_apply,scan_apply,outer_apply,outer_apply,smul_dotProduct,smul_dotProduct,a]

end Rank41.Radial

#print axioms Rank41.Radial.port_scan
#print axioms Rank41.Radial.scan_link
