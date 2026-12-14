import ExtraSparse

/-! # A fixed representative on a sparse support -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter

variable {n : ℕ} {r : Radial n} {b : V} {B : r.pairSpace} {w : Words n}


namespace Split
variable (s : Split r)

def Fixed (b : V) : Prop :=
  ∀ I : Set (Fin n), (∀ v ∈ r.realWords, v ∈ mask I → v = 0) →
    ∀ v ∈ r.thin b, v + s.k ∈ mask I → v = 0

theorem fix_general {P : V → Prop} (gen : General P) :
    ∃ Q, General Q ∧ ∀ b, Q b → P b ∧ s.Fixed b := by
  let J := {I : Set (Fin n) // ∃ v ∈ r.realWords, v ≠ 0 ∧ v + s.k ∈ mask I}
  choose v hv nv kv using (fun i : J => i.property)
  let L (i : J) := LinearMap.ker (r.splitWord (v i)).vecMulLinear
  have good (i : J) : L i ≠ ⊤ := by
    intro h
    have e : r.splitWord (v i) = 0 := by
      apply Matrix.vecMul_injective
      funext x
      change vecMul x (r.splitWord (v i)) = vecMul x 0
      rw [vecMul_zero]
      exact (show x ∈ L i from h.ge Submodule.mem_top)
    have eq := (r.split_real (hv i)).2
    rw [e,map_zero] at eq
    exact nv i eq.symm
  refine ⟨_,gen.avoid L good,fun b h => ⟨h.1,?_⟩⟩
  intro I no x m a
  by_contra ne
  let i : J := ⟨I,x,m.1,ne,a⟩
  have p := (mask I).sub_mem a (kv i)
  rw [add_sub_add_right_eq_sub] at p
  have e := sub_eq_zero.mp (no _ (r.realWords.sub_mem m.1 (hv i)) p)
  apply h.2 i
  change vecMul b (r.splitWord (v i)) = 0
  rw [← e]
  exact m.2

variable {s}

theorem Fixed.pinned (h : s.Fixed b) {I : Set (Fin n)}
    (no : ∀ v ∈ r.realWords, v ∈ mask I → v = 0) (a : w ∈ s.packet b)
    (m : w ∈ mask I) : w ∈ line s.k := by
  obtain ⟨v,hv,_,d,rfl⟩ := Submodule.mem_sup.mp a
  obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp d
  by_cases nt : t = 0
  · rw [nt,zero_smul,add_zero] at m ⊢
    rw [no _ hv.1 m]
    exact Submodule.zero_mem _
  have z := (mask I).smul_mem t⁻¹ m
  rw [smul_add,inv_smul_smul₀ nt] at z
  have k := h I no _ ((r.thin b).smul_mem _ hv) z
  rw [(smul_eq_zero.mp k).resolve_left (inv_ne_zero nt),zero_add]
  exact Submodule.mem_span_singleton.mpr ⟨_,rfl⟩

end Split

end Rank41.Extra

#print axioms Rank41.Extra.Split.fix_general
#print axioms Rank41.Extra.Split.Fixed.pinned
