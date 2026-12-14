import ExtnExchange

/-! # The equation for the contracted quadratic -/

noncomputable section
namespace Rank41.Extn
open Module Matrix Rank41.Incidence Radial Motion Pencil Filter
variable {n : ℕ} (r : Radial n)

def point (l : Form) : Wave →ₗ[ℂ] V :=
  LinearMap.pi fun i => l.comp (LinearMap.applyₗ (Pi.single i (1 : ℂ) : V))

theorem point_dot (l : Form) (M : Wave) (a : V) : point l M ⬝ᵥ a = l (M a) := by
  obtain ⟨z,hz⟩ := dot_form (l.comp M)
  have e : point l M = z := by
    funext i
    change (l.comp M) (Pi.single i 1) = z i
    rw [hz,single_dotProduct,one_mul]
  rw [e,dotProduct_comm]
  exact (hz a).symm

theorem point_pair (l : Form) (p q : T) : point l (pair p q) = l q • p.1 + l p • q.1 := by
  apply sub_eq_zero.mp
  apply dot_tests
  intro a
  rw [dotProduct_comm,sub_dotProduct,point_dot,pair_apply,map_add,map_smul,map_smul,
    add_dotProduct,smul_dotProduct,smul_dotProduct,smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul]
  ring

variable {r} {b c : V} {B C U W : r.pairSpace} {p q u v : T}

namespace Single

def mark (s : Single r) (b c : V) (B : r.pairSpace) :=
  point ((s.β c).comp (r.shot b B))

theorem mark_dot (s : Single r) (B : r.pairSpace) (M : Wave) (b c a : V) :
    s.mark b c B M ⬝ᵥ a = s.β c (r.shot b B (M a)) := point_dot _ _ _

theorem mark_mem (s : Single r) (B : r.pairSpace) {M : Wave} (sym : Symmetric M)
    (b c : V) : s.mark b c B M ∈ LinearMap.range (head.comp M) := by
  apply symm_range sym
  intro a e
  rw [s.mark_dot,s.β_samples]
  change s.β c (send r.F (r.surface b (M a).1) B.val) = 0
  rw [e,map_zero]
  rw [show send r.F 0 B.val = 0 from map_zero (pack _ _),map_zero]

def equations (s : Single r) (b : V) : Submodule ℂ Wave where
  carrier := {M | Symmetric M ∧ ∀ B ∈ r.onPlane b, ∀ c a,
    s.σ c (r.shot b B (M a)) + vecMul a (s.T₀ (s.mark b c B M)) = 0}
  zero_mem' := by
    refine ⟨fun a b => ?_,fun B _ c a => ?_⟩
    · simp
    · simp
  add_mem' := by
    rintro M N ⟨h,u⟩ ⟨k,v⟩
    refine ⟨fun a b => ?_,fun B m c a => ?_⟩
    · rw [LinearMap.add_apply,LinearMap.add_apply,Prod.fst_add,Prod.fst_add,add_dotProduct,
        add_dotProduct,h,k]
    · rw [LinearMap.add_apply,map_add,map_add,map_add,map_add,vecMul_add,add_add_add_comm,u B m,
        v B m,add_zero]
  smul_mem' := by
    rintro t M ⟨h,u⟩
    refine ⟨fun a b => ?_,fun B m c a => ?_⟩
    · rw [LinearMap.smul_apply,LinearMap.smul_apply,Prod.smul_fst,Prod.smul_fst,
        smul_dotProduct,smul_dotProduct,h]
    · rw [LinearMap.smul_apply,map_smul,map_smul,map_smul,map_smul,vecMul_smul,
        ← smul_add,u B m,smul_zero]

theorem pair_signal (s : Single r) (B : r.pairSpace) (b c a : V) (p q : T) :
    s.σ c (r.shot b B (pair p q a)) + vecMul a (s.T₀ (s.mark b c B (pair p q))) =
    vecMul a (s.field c p (r.shot b B q) + s.field c q (r.shot b B p)) := by
  simp only [mark,point_pair,LinearMap.comp_apply,pair_apply,field,map_add,map_smul,
    vecMul_add,vecMul_smul,vecMul_vecMulVec]
  rw [dotProduct_comm a p.1,dotProduct_comm a q.1]
  abel

theorem bracket_mem (s : Single r) (g : r.Covered) (f : s.Flows b)
    (k : ∀ B ∈ r.onPlane b, ∀ i, r.F.right i U.val = 0 → r.F.right i B.val = 0)
    {X : Type} [AddCommGroup X] [Module ℂ X] (P Q : X →ₗ[ℂ] T)
    (matchAt : ∀ x, r.shot b U (P x) = r.shot b W (Q x)) (x y : X) :
    bracket P Q x y ∈ s.equations b := by
  refine ⟨symmetric_bracket P Q x y,?_⟩
  intro B m c a
  rw [bracket_apply,LinearMap.sub_apply,map_sub,map_sub,map_sub,map_sub,vecMul_sub,
    sub_add_sub_comm,s.pair_signal,s.pair_signal,
    s.field_match g f m (k B m) (matchAt x) (matchAt y),sub_self]

end Single
end Rank41.Extn

#print axioms Rank41.Extn.Single.bracket_mem
