import ExtraDuo

/-! # Preserving proportional readings to first order -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter

open Poles
variable {r : Radial 40} {s : Split r} {b : V} {B : r.pairSpace} {J : Finset (Fin 40)}


namespace Split
variable (s : Split r)

def Moves (b : V) := ∀ ij, ∀ x ∈ shared r ij, s.tandem ij b x = 0 →
    ∀ c, ∃ y ∈ shared r ij, s.tandem ij b y + s.tandem ij c x = 0

theorem moves_general {P : V → Prop} (p : General P) :
    ∃ Q, General Q ∧ ∀ b, Q b → P b ∧ s.Moves b := by
  let _ := Module.addCommMonoidToAddCommGroup ℂ (M := r.E)
  have v (ij : Fin 40 × Fin 40) := peak_general p (s.tandem ij) (fun _ : Unit => shared r ij)
  choose Q h k using v
  refine ⟨_,joint_general p (all_general h),fun b m => ⟨m.1,?_⟩⟩
  intro ij x e u c
  obtain ⟨y,d,l⟩ := (k ij _ (m.2 ij)).2 () x e u c
  exact ⟨-y,Submodule.neg_mem _ d,by rw [map_neg,l,neg_add_cancel]⟩

theorem tandem_eq (i j : Fin 40) (x : Duo r) :
    s.tandem (i,j) b x = ((r.slice b x.1,r.slice b x.2),s.seenAt i b x.1 - s.seenAt j b x.2) := by
  rw [sub_eq_add_neg]
  rfl

variable {s}

theorem Moves.pair (k : s.Moves b) {i j : Fin 40} (m : B ∈ r.onPlane b)
    {t : ℂ} (w : word r B i = t * word r B j)
    (u : s.seenAt i b B = t • s.seenAt j b B) (c : V) :
    ∃ A D : r.pairSpace, word r A i = word r D j ∧
      r.slice b A + r.slice c B = 0 ∧ r.slice b D + t • r.slice c B = 0 ∧
      s.seenAt i b A + s.seenAt i c B = s.seenAt j b D + t • s.seenAt j c B := by
  have z : s.tandem (i,j) b (B,t • B) = 0 := by
    rw [tandem_eq]
    simp only [map_smul,u,sub_self,show r.slice b B = 0 from m,smul_zero]
    rfl
  obtain ⟨⟨A,D⟩,e,x⟩ := k (i,j) (B,t • B) ((shared_iff _ _).mpr (by
    change word r B i = word r (t • B) j
    rw [map_smul,Pi.smul_apply,smul_eq_mul,w])) z c
  rw [tandem_eq,tandem_eq] at x
  simp only [map_smul,Prod.mk_add_mk,Prod.mk_eq_zero] at x
  refine ⟨A,D,(shared_iff _ _).mp e,x.1.1,x.1.2,?_⟩
  exact sub_eq_zero.mp (by rw [add_sub_add_comm]; exact x.2)

end Split

end Rank41.Extra

#print axioms Rank41.Extra.Split.moves_general
#print axioms Rank41.Extra.Split.Moves.pair
