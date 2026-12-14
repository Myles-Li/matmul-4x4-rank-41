import CubMeet

/-! # All but finitely many singular columns lie on a single projective line -/

noncomputable section
namespace Rank41.Cub
open Module Matrix Rank41.Incidence
open CoefficientRankSum RectangularCompletion Restriction Pencil
open scoped Classical

open Filter

variable {r : Radial 40} {D H : Submodule ℂ V}

theorem Context.finite (h : Context r) :
    ∃ S : Set (Submodule ℂ V), S.Finite ∧ (∀ L ∈ S, finrank ℂ L ≤ 2 ∧ L ≤ perp r.y) ∧
      ∀ z : perp r.y, z ≠ 0 → ¬Function.Injective (r.cut z) → ∃ L ∈ S, z.val ∈ L := by
  obtain ⟨S,hS,dim,k⟩ := h.cover
  let T := S ∪ Set.range (ground r.F)
  have fin : T.Finite := hS.union (Set.finite_range _)
  let W := (fun L => L ⊓ perp r.y) '' T
  refine ⟨{L ∈ W | finrank ℂ L ≤ 2},(fin.image _).subset (fun _ p => p.1),?_,?_⟩
  · rintro _ ⟨⟨L,_,rfl⟩,p⟩
    exact ⟨p,inf_le_right⟩
  intro z nz q
  rw [injective_iff_map_eq_zero] at q
  push Not at q
  obtain ⟨x,c,nx⟩ := q
  have al := r.cut_zero c
  have nu := r.first_ne nz nx c
  let s := r.missing z x.val.1
  let K := ground r.F s
  by_cases a : K = ⊤
  · obtain ⟨L,m,b,_⟩ := k z nz _ (r.slotmem.mpr ⟨_,al⟩) nu a
    exact ⟨L ⊓ perp r.y,⟨⟨L,Or.inl m,rfl⟩,(Submodule.finrank_mono inf_le_left).trans (dim _ m)⟩,
      b,z.property⟩
  have high := r.two_in_fiber nz nu al
  obtain ⟨w,nw,t⟩ := second_fiber h.rich.reg s (show z.val ≠ 0 from fun e => nz (Subtype.ext e))
  have l : z.val ∈ K := has_column ((by decide : 0 < 2).trans_le high)
  have m : w ∈ K := has_column ((by decide : 0 < 2).trans_le (high.trans t))
  have b := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr a)
  have u := Submodule.finrank_lt_finrank_of_lt (show K ⊓ perp r.y < K from
    lt_of_le_of_ne inf_le_left (fun e => nw (show w ∈ K ⊓ perp r.y from e.ge m).2))
  rw [finrank_top,dimV] at b
  exact ⟨_,⟨⟨K,Or.inr ⟨s,rfl⟩,rfl⟩,Nat.le_of_lt_succ (u.trans_le (Nat.le_of_lt_succ b))⟩,
    l,z.property⟩

theorem along_injective {z w : perp r.y} (j : Function.Injective (r.cut w)) :
    ∀ᶠ t : ℂ in cofinite, Function.Injective (r.cut (z+t • w)) := by
  have a := (neg_injective (G := ℂ)).tendsto_cofinite.eventually
    (Motion.keep_injective (r.cut w) (r.cut z) j)
  filter_upwards [a] with t ht
  change Function.Injective (array r (z+t • w))
  rw [map_add,map_smul]
  have e : array r z + t • array r w = r.cut z - (-t) • r.cut w := by
    apply LinearMap.ext
    intro x
    rw [LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.smul_apply,
      neg_smul,sub_neg_eq_add]
    rfl
  rw [e]
  exact ht

theorem finite_in_plane (h : Context r) (b : finrank ℂ D ≤ 2) (l : D ≤ perp r.y)
    (nc : ¬ Component r D) :
    ∃ S : Set (Submodule ℂ V), S.Finite ∧ (∀ L ∈ S, finrank ℂ L ≤ 1) ∧
      ∀ z : perp r.y, z.val ∈ D → ¬Function.Injective (r.cut z) → ∃ L ∈ S, z.val ∈ L := by
  rcases b.eq_or_lt with b | b
  · have k : ∃ w : perp r.y, w.val ∈ D ∧ Function.Injective (r.cut w) := by
      by_contra! bad
      exact nc ⟨b,l,bad⟩
    obtain ⟨w,hw,j⟩ := k
    have nw : w ≠ 0 := by
      intro e
      subst w
      have q : Function.Injective (array r 0) := j
      rw [map_zero] at q
      have p := LinearMap.finrank_range_of_inj q
      rw [LinearMap.range_zero,finrank_bot,h.entries] at p
      contradiction
    obtain ⟨u,p⟩ := basis_of b l hw nw
    let T := {t : ℂ | ¬Function.Injective (r.cut (u+t • w))}
    have f : T.Finite := eventually_cofinite.mp (along_injective j)
    let R (t : ℂ) := ray (u.val+t • w.val)
    refine ⟨insert (ray w.val) (R '' T),(f.image R).insert _,?_,?_⟩
    · rintro _ (rfl|⟨a,_,rfl⟩) <;> exact dim_ray _
    intro z hz bad
    rw [p.eq] at hz
    obtain ⟨v,hv,y,hy,e⟩ := Submodule.mem_sup.mp hz
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hv
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hy
    by_cases q : c = 0
    · rw [q,zero_smul,add_zero] at e
      exact ⟨_,Or.inl rfl,Submodule.mem_span_singleton.mpr ⟨a,e⟩⟩
    have z0 : c • (u + (a/c) • w) = z := by
      apply Subtype.ext
      change c • (u.val + (a/c) • w.val) = z.val
      rw [smul_add,smul_smul,mul_div_cancel₀ _ q,add_comm,e]
    have m : a/c ∈ T := by
      intro inj
      apply bad
      change Function.Injective (array r z)
      rw [← z0,map_smul]
      exact (injective_iff_map_eq_zero _).mpr fun x g =>
        (injective_iff_map_eq_zero _).mp inj x ((smul_eq_zero.mp g).resolve_left q)
    exact ⟨R (a/c),Or.inr ⟨_,m,rfl⟩,Submodule.mem_span_singleton.mpr
      ⟨c,congrArg Subtype.val z0⟩⟩
  exact ⟨{D},Set.finite_singleton _,fun _ p => (Set.mem_singleton_iff.mp p).symm ▸
    Nat.le_of_lt_succ b,fun _ m _ => ⟨_,rfl,m⟩⟩

end Rank41.Cub

#print axioms Rank41.Cub.Context.finite
#print axioms Rank41.Cub.finite_in_plane
