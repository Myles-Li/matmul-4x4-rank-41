import SevenBridge

/-! # A pencil on a fixed support has a singular member -/

noncomputable section
namespace Rank41.Seven
open Module Matrix Rank41.Incidence Rank41.Radial
open Pencil Restriction Twv


variable {D : Submodule ℂ V} {S : Submodule ℂ (End ℂ V)}

theorem support_sym {T : End ℂ V} (a : Sym T) (h : LinearMap.range T ≤ D) :
    ann D ≤ LinearMap.ker T := by
  intro x k
  apply LinearMap.mem_ker.mpr
  apply dot_tests
  intro z
  rw [a]
  exact ann_iff.mp k _ (h ⟨_,rfl⟩)

theorem support_line (d : 0 < finrank ℂ D)
    (k : ∀ T ∈ S, Sym T) (l : ∀ T ∈ S, LinearMap.range T ≤ D)
    (r : ∀ T ∈ S, T ≠ 0 → finrank ℂ D ≤ rk T) : finrank ℂ S ≤ 1 := by
  obtain ⟨H,h⟩ := Submodule.exists_isCompl (ann D)
  have e : finrank ℂ H = finrank ℂ D := by
    have q := Submodule.finrank_add_eq_of_isCompl h
    rw [dimV] at q
    have a := ann_dim D
    omega
  let : AddCommGroup H := Module.addCommMonoidToAddCommGroup ℂ
  let : AddCommGroup D := Module.addCommMonoidToAddCommGroup ℂ
  let f (T : S) : H →ₗ[ℂ] D :=
    (T.val.domRestrict H).codRestrict D (fun x => l _ T.property ⟨x.val,rfl⟩)
  have zero (T : End ℂ V) (a : T ∈ S) (x : H) (n : x ≠ 0) (z : T x.val = 0) : T = 0 := by
    by_contra b
    have u := r T a b
    have q := T.finrank_range_add_finrank_ker
    rw [dimV] at q
    have j : ann D = LinearMap.ker T :=
      Submodule.eq_of_le_of_finrank_le (support_sym (k T a) (l T a)) (by
        have t := ann_dim D
        unfold rk at u
        omega)
    exact n (Subtype.ext (Submodule.disjoint_def.mp h.disjoint _ (j.ge z) x.property))
  by_cases p : S = ⊥
  · rw [p,finrank_bot];decide
  obtain ⟨U,m,n⟩ := Submodule.exists_mem_ne_zero_of_ne_bot p
  have sub : S ≤ Submodule.span ℂ {U} := by
    intro T a
    rcases singular_member (f ⟨U,m⟩) (f ⟨T,a⟩) (e.symm ▸ d) e.ge with
      ⟨x,nx,z⟩|⟨c,x,nx,z⟩
    · exact (n (zero U m x nx (congrArg Subtype.val z))).elim
    have t : T - c • U = 0 := zero _ (S.sub_mem a (S.smul_mem _ m)) x nx
      (sub_eq_zero.mpr (congrArg Subtype.val z))
    exact Submodule.mem_span_singleton.mpr ⟨c,(sub_eq_zero.mp t).symm⟩
  exact (Submodule.finrank_mono sub).trans (finrank_span_singleton n).le

end Rank41.Seven

#print axioms Rank41.Seven.support_line
