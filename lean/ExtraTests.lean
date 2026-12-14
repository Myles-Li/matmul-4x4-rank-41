import ExtraTarget

/-! # Square evaluations and missing rows in the output quotient -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter

open Poles
variable {r : Radial 40} {s : Split r} {b : V} {B : r.pairSpace} {J : Finset (Fin 40)}


namespace Split
variable (s)

theorem product_value (g : r.Covered) (m : B ∈ r.onPlane b) (M : Mat4)
    (ok : Respects r.F r.X M) (x : T) :
    s.Z B (read r M * read r (r.panel b x)) = s.effects.mkQ (M * s.H b B x) := by
  rw [Z,LinearMap.comp_apply,syn_eq,mul_assoc,shot_eq g,read_scale,← s.H_eq g m]
  change s.effects.mkQ (r.decode M (_ + _)) = _
  rw [map_add,map_smul,r.decode_x _ ok,map_add,map_smul,s.discard,smul_zero,add_zero]

theorem square (a : Trial r s) (m : B ∈ r.onPlane b) (p : Poles.Pair) :
    s.Z B (squares r b p) = 0 := by
  rw [squares,s.product_value a.g.cov m _ (r.panel_off a.g.cov _ _)]
  obtain ⟨y,k⟩ := s.H_row a.g.cov a.ready m (slot p.val.2)
  rw [r.panel_mul _ _ _ y,k,vecMulVec_zero,map_zero]

theorem field (g : r.Covered) (m : B ∈ r.onPlane b) (w a : V) (x : T) :
    s.Z B (read r (r.surface w a) * read r (r.panel b x)) =
      s.effects.mkQ (vecMulVec a (vecMul w (s.H b B x))) := by
  rw [s.product_value g m _ (r.surface_off g _ _),r.surface_mul]
  exact (s.decomp (r.shot_simult g m (show r.shot b B x ∈ LinearMap.range (r.shot b B)
    from ⟨_,rfl⟩))).1

def mute (B : r.pairSpace) := hidden r B \ s.block
def lost (B : r.pairSpace) := testsOn r.F (s.mute B)

theorem lost_iff {C : Mat4} : C ∈ s.lost B ↔
    C ∈ orthMat (LinearMap.range (syn r B) ⊔ s.effects) := by
  rw [orthMat_iff]
  constructor
  · intro h M u
    obtain ⟨_,⟨w,rfl⟩,_,⟨v,hv,rfl⟩,rfl⟩ := Submodule.mem_sup.mp u
    have z : C ∈ testsOn r.F (hidden r B) :=
      fun i hi => h _ (fun t => hi (Finset.mem_sdiff.mp t).1)
    rw [map_add,syn_test z,zero_add,r.pair_out]
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : i ∈ s.block
    · rw [h _ (fun t => (Finset.mem_sdiff.mp t).2 hi),mul_zero]
    rw [(off_iff _ _).mp hv i (Finset.mem_compl.mpr hi),zero_mul]
  intro k i hi
  rw [pairing_swap]
  by_cases m : i ∈ s.block
  · exact k _ (Submodule.mem_sup_right (s.elementary m))
  have ne : word r B i ≠ 0 := fun z => hi (Finset.mem_sdiff.mpr ⟨hidden_iff.mpr z,m⟩)
  have y := k _ (Submodule.mem_sup_left (show syn r B (Pi.single i 1) ∈
    LinearMap.range (syn r B) from ⟨_,rfl⟩))
  rw [syn_single,map_smul] at y
  exact (smul_eq_zero.mp y).resolve_left ne

theorem lost_row (g : r.Covered) (m : B ∈ r.onPlane b)
    {C : Mat4} (k : C ∈ s.lost B) (a : V) (x : T) :
    s.H b B x *ᵥ vecMul a C = 0 := by
  apply dot_tests
  intro w
  have u := s.field g m w a x
  rw [Z,LinearMap.comp_apply,← sub_eq_zero,← map_sub,Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero] at u
  have sub : vecMulVec a (vecMul w (s.H b B x)) ∈ LinearMap.range (syn r B) ⊔ s.effects := by
    have l := (Submodule.mem_sup_right (S := LinearMap.range (syn r B)) u)
    exact (Submodule.sub_mem_iff_right _ (Submodule.mem_sup_left (show syn r B (read r (r.surface w a) * read r (r.panel b x)) ∈ LinearMap.range (syn r B) from ⟨_,rfl⟩))).mp l
  have t := (orthMat_iff _ _).mp ((s.lost_iff).mp k) _ sub
  rw [pairing_outer,dotProduct_mulVec,dotProduct_comm,← dotProduct_mulVec] at t
  exact t

end Split

end Rank41.Extra

#print axioms Rank41.Extra.Split.square
#print axioms Rank41.Extra.Split.lost_row
