import TwvDouble

/-! # Two independent row tests on a large pair of rows -/

noncomputable section
namespace Rank41.Twv
open Module Matrix Rank41.Incidence Rank41.Radial



open Pencil

abbrev PlaneRows := V × V
abbrev Test := Two × Two

def hit (x : V) : PlaneRows →ₗ[ℂ] Two :=
  (dotLeft x).prodMap (dotLeft x)

theorem hit_eq (x : V) (s : PlaneRows) :
    hit x s = (x ⬝ᵥ s.1,x ⬝ᵥ s.2) := rfl

abbrev keep (R : Submodule ℂ PlaneRows) (x : V) := R ⊓ LinearMap.ker (hit x)

theorem keep_iff {R : Submodule ℂ PlaneRows} {x : V} {s : PlaneRows} :
    s ∈ keep R x ↔ s ∈ R ∧ hit x s = 0 := Iff.rfl

theorem restrict_count {X Y : Type} [AddCommGroup X] [Module ℂ X] [Module.Finite ℂ X]
    [AddCommGroup Y] [Module ℂ Y] (S : Submodule ℂ X) (f : X →ₗ[ℂ] Y) :
    rk (f.domRestrict S) + finrank ℂ (S ⊓ LinearMap.ker f : Submodule ℂ X) =
      finrank ℂ S := by
  have eq : (LinearMap.ker (f.domRestrict S)).map S.subtype = S ⊓ LinearMap.ker f := by
    ext x
    constructor
    · rintro ⟨u,h,rfl⟩; exact ⟨u.property,h⟩
    · rintro ⟨m,h⟩; exact ⟨⟨_,m⟩,h,rfl⟩
  rw [← eq,Submodule.finrank_map_subtype_eq]
  exact (f.domRestrict S).finrank_range_add_finrank_ker

theorem two_avoid {u v : V} (nu : u ≠ 0) (nv : v ≠ 0) :
    ∃ x : V, x ⬝ᵥ u ≠ 0 ∧ x ⬝ᵥ v ≠ 0 := by
  obtain ⟨a,ha⟩ := normalized_dot nu
  obtain ⟨b,hb⟩ := normalized_dot nv
  by_cases av : v ⬝ᵥ a = 0
  · by_cases bu : u ⬝ᵥ b = 0
    · exact ⟨a+b,by rw [dotProduct_comm,dotProduct_add,ha,bu,add_zero]; exact one_ne_zero,
        by rw [dotProduct_comm,dotProduct_add,av,hb,zero_add]; exact one_ne_zero⟩
    exact ⟨b,by rwa [dotProduct_comm],by rw [dotProduct_comm,hb]; exact one_ne_zero⟩
  exact ⟨a,by rw [dotProduct_comm,ha]; exact one_ne_zero,by rwa [dotProduct_comm]⟩

theorem one_hit {R : Submodule ℂ PlaneRows} {H : Submodule ℂ V} (s : R ≤ H.prod H)
    (d : finrank ℂ H < finrank ℂ R) :
    ∃ x : V, x ≠ 0 ∧ Function.Surjective ((hit x).domRestrict R) := by
  let f : R →ₗ[ℂ] H := ((LinearMap.fst ℂ V V).domRestrict R).codRestrict H
    (fun x => (s x.property).1)
  let g : R →ₗ[ℂ] H := ((LinearMap.snd ℂ V V).domRestrict R).codRestrict H
    (fun x => (s x.property).2)
  obtain ⟨u,hu,nu⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := f) d)
  obtain ⟨v,hv,nv⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := g) d)
  have p : u.val.1 = 0 := congrArg Subtype.val (show f u = 0 from hu)
  have q : v.val.2 = 0 := congrArg Subtype.val (show g v = 0 from hv)
  obtain ⟨x,a,b⟩ := two_avoid (u := v.val.1) (v := u.val.2)
    (fun e => nv (Subtype.ext (Prod.ext e q))) (fun e => nu (Subtype.ext (Prod.ext p e)))
  refine ⟨x,fun e => a (by rw [e,zero_dotProduct]),?_⟩
  rintro ⟨l,m⟩
  refine ⟨(l/(x ⬝ᵥ v.val.1)) • v + (m/(x ⬝ᵥ u.val.2)) • u,?_⟩
  rw [map_add,map_smul,map_smul]
  change _ • hit x v.val + _ • hit x u.val = _
  apply Prod.ext <;> simp [hit_eq,p,q,div_mul_cancel₀ _ a,div_mul_cancel₀ _ b]

end Rank41.Twv

#print axioms Rank41.Twv.one_hit
