import ColumnVariation
import RigidNormals

/-! # One visible column outside every rigid normal -/

noncomputable section
namespace Rank41.Radial
open Module Matrix Rank41.Incidence
variable {n : ℕ} (r : Radial n)

open Motion


open Pencil
noncomputable abbrev masks (n : ℕ) := Set (Set (Fin n))
noncomputable def normals (S : masks n) : Submodule ℂ V where
  carrier := {b | ∀ s ∈ S, ∀ z ∈ r.allBlind s, b ⬝ᵥ z.val = 0}
  zero_mem' := fun _ _ _ _ => zero_dotProduct _
  add_mem' := fun hx hy s hs z hz => by rw [add_dotProduct,hx s hs z hz,hy s hs z hz,add_zero]
  smul_mem' := fun t _ hx s hs z hz => by rw [smul_dotProduct,hx s hs z hz,smul_zero]

noncomputable def forbidden : Set (Submodule ℂ V) :=
  ⋃ (s : Set (Fin n)) (S : masks n), rigid r.family r.y (r.supported s) (r.normals S)

theorem finite_forbidden : r.forbidden.Finite :=
  Set.finite_iUnion fun _ => Set.finite_iUnion fun _ =>
    rigid_finite _ _ _ _ r.g.toFrame.right_ne (fun _ _ w _ => w.property)

noncomputable def vanishing (D : Submodule ℂ V) : Submodule ℂ (perp r.y) where
  carrier := {z | ∀ x ∈ D, x ⬝ᵥ z.val = 0}
  zero_mem' := fun _ _ => dotProduct_zero _
  add_mem' := fun hx hy w m => by rw [Submodule.coe_add,dotProduct_add,hx w m,hy w m,add_zero]
  smul_mem' := fun t _ hx w m => by rw [Submodule.coe_smul,dotProduct_smul,hx w m,smul_zero]

theorem free_column : ∃ z : perp r.y, z ≠ 0 ∧ r.visible z ∧
    ∀ b, FreeRow r.y b → b ⬝ᵥ z.val = 0 → normalSpace r.y b ∉ r.forbidden := by
  let : Finite ↥r.forbidden := r.finite_forbidden
  let K := (Set (Fin n)) ⊕ ↥r.forbidden
  let L : K → Submodule ℂ (perp r.y) := Sum.elim r.allBlind (fun i => r.vanishing i.val)
  have d := perp_dim r.g.toFrame.right_ne
  obtain ⟨z,nz,h⟩ := choose_direction L d
  have top (i : K) (m : z ∈ L i) : L i = ⊤ :=
    Submodule.eq_top_of_finrank_eq (le_antisymm ((Submodule.finrank_le _).trans d.le)
      (h i m) |>.trans d.symm)
  refine ⟨z,nz,fun s => top (Sum.inl s),?_⟩
  intro b nb bz k
  have u : z ∈ r.vanishing (normalSpace r.y b) := by
    intro x hx
    by_contra n
    exact normal_iff.mp ⟨_,z.property,bz,n⟩ hx
  have e : r.vanishing (normalSpace r.y b) = ⊤ := top (Sum.inr ⟨_,k⟩) u
  obtain ⟨w,hw,n⟩ := nb
  have m : (⟨w,hw⟩ : perp r.y) ∈ r.vanishing (normalSpace r.y b) := by rw [e]; exact Submodule.mem_top
  exact n (m _ (Submodule.mem_sup_right (in_ray b)))

theorem visible_sees {z : perp r.y} (nz : z ≠ 0) (p : r.visible z) : Sees r.F z.val := by
  intro w nw
  have t := blind_rank r.F r.y r.correct r.yv r.g.detects
    (vecMulVec_ne_zero (show z.val ≠ 0 from fun e => nz (Subtype.ext e)) nw)
  rw [show blind r.F r.y (dark r.F (vecMulVec z.val w)) = ⊤ from p _
    (blind_mem _ _ r.correct z nw),finrank_top,Nat.sub_self,zero_mul] at t
  exact Nat.eq_zero_of_le_zero t

theorem outside_forbidden {B : r.pairSpace} {b : V} (nb : FreeRow r.y b)
    (py : r.family r.y B = 0) (pb : r.family b B = 0)
    (k : normalSpace r.y b ∉ r.forbidden) :
    ∃ c, normalPair r.y b c ∧ r.preserve b c ∧ r.Varies b c B := by
  let s := dark r.F B.val
  let S : masks n := {t | ∀ z ∈ r.allBlind t, b ⬝ᵥ z.val = 0}
  by_contra bad
  apply k
  apply Set.mem_iUnion.mpr
  refine ⟨s,Set.mem_iUnion.mpr ⟨S,b,B,rfl,nb,fun _ a => a,fun _ a => a,py,pb,?_⟩⟩
  intro c m h
  obtain ⟨C,mC,e⟩ := h
  by_contra n
  exact bad ⟨c,normal_iff.mpr n,fun t ht => m t ht,C,mC,e.symm⟩

end Rank41.Radial

#print axioms Rank41.Radial.free_column
#print axioms Rank41.Radial.outside_forbidden
