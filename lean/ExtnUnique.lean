import ExtnTravel

/-! # At most one global quadratic relation, and at most two on a square's support -/

noncomputable section
namespace Rank41.Extn
open Module Matrix Rank41.Incidence Radial Motion Pencil Filter
variable {n : ℕ} (r : Radial n)

variable {r} {b : V} {B W : r.pairSpace} {s : SquareOf (heat r b B)}
    {S : Submodule ℂ Quad} {p : Form}

def respects (S : Submodule ℂ Quad) (r : Radial n) (b : V) (B : r.pairSpace) :=
  S ≤ symmetric ∧ ∀ Q ∈ S, Fits r b B Q

def coordinates (l p : Form) : Quad →ₗ[ℂ] ℂ × ℂ :=
  (p.comp (LinearMap.applyₗ l)).prod (p.comp (LinearMap.applyₗ p))

theorem Allows.coordinates_inj (d : Allows r b B s p) (a : Good r b)
    (m : B ∈ r.onPlane b) (nB : B ≠ 0) (h : respects S r b B) :
    Function.Injective ((coordinates s.l p).domRestrict S) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro Q e
  have q : Sym Q.val := h.1 Q.property
  have u := h.2 _ Q.property
  have z := s.contracted (heat_contract _ _ _ u)
  have z₁ : p (Q.val s.l) = 0 := congrArg Prod.fst e
  have z₂ : p (Q.val p) = 0 := congrArg Prod.snd e
  exact Subtype.ext (d.detect a m nB q u (LinearMap.mem_ker.mpr (Prod.ext z z₁))
    (LinearMap.mem_ker.mpr (Prod.ext ((q _ _).trans z₁) z₂)))

theorem Allows.rigid (d : Allows r b B s 0) (a : Good r b) (m : B ∈ r.onPlane b)
    (nB : B ≠ 0) {Q : Quad} (q : Sym Q) (h : Fits r b B Q) : Q = 0 := by
  have z := s.contracted (heat_contract _ _ _ h)
  apply d.detect a m nB q h
  · exact LinearMap.mem_ker.mpr (Prod.ext z rfl)
  rw [map_zero]
  exact Submodule.zero_mem _

theorem Good.two_relations (a : Good r b) (t : Travels r b r.simult)
    (m : B ∈ r.onPlane b) (nB : B ≠ 0) (s : SquareOf (heat r b B))
    (h : respects S r b B) : finrank ℂ S ≤ 2 := by
  obtain ⟨W,w,n⟩ := a.other m
  obtain ⟨k⟩ := companion (a.plays m) (a.plays w) s
  have le := LinearMap.finrank_le_finrank_of_injective
    ((a.allows t m w n k).coordinates_inj a m nB h)
  rwa [finrank_prod,finrank_self] at le

theorem onto_same {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module ℂ X] [Module ℂ Y]
    [FiniteDimensional ℂ X] [FiniteDimensional ℂ Y] (L : X →ₗ[ℂ] Y)
    (d : finrank ℂ X = finrank ℂ Y) (i : Function.Injective L) : Function.Surjective L :=
  (LinearMap.injective_iff_surjective_of_finrank_eq_finrank d).mp i

theorem Good.one_relation (a : Good r b) (t : Travels r b r.simult)
    (h : ∀ U ∈ r.onPlane b, respects S r b U) : finrank ℂ S ≤ 1 := by
  obtain ⟨B,m,nB,⟨s⟩⟩ := a.root
  obtain ⟨W,w,n⟩ := a.other m
  obtain ⟨k⟩ := companion (a.plays m) (a.plays w) s
  let L := (coordinates s.l k.p).domRestrict S
  have inj : Function.Injective L := (a.allows t m w n k).coordinates_inj a m nB (h _ m)
  by_contra! large
  have eq : finrank ℂ S = finrank ℂ (ℂ × ℂ) := by
    rw [finrank_prod,finrank_self]
    exact le_antisymm (a.two_relations t m nB s (h _ m)) large
  have su := onto_same (X := S) (Y := ℂ × ℂ) L eq inj
  have live : k.p ≠ 0 := by
    intro z
    obtain ⟨Q,hQ⟩ := su (0,1)
    have e : k.p (Q.val k.p) = 1 := congrArg Prod.snd hQ
    rw [z,LinearMap.zero_apply] at e
    exact zero_ne_one e
  have both (c d : ℂ) :
      ((2:ℂ) * c) • heat r b W s.x k.y + d • heat r b W k.y k.y = 0 := by
    obtain ⟨Q,hQ⟩ := su (c,d)
    have q : Sym Q.val := (h _ m).1 Q.property
    have z := s.contracted (heat_contract r b B ((h _ m).2 Q.val Q.property))
    have u := heat_contract r b W ((h _ w).2 Q.val Q.property)
    rw [k.contracted (a.plays w) _ q,z,zero_smul,zero_add,
      show k.p (Q.val s.l) = c from congrArg Prod.fst hQ,
      show k.p (Q.val k.p) = d from congrArg Prod.snd hQ] at u
    exact u
  rcases k.hits (a.plays w) live with p|p
  · have z := both 1 0
    rw [mul_one,zero_smul,add_zero,smul_eq_zero] at z
    exact p (z.resolve_left two_ne_zero)
  exact p (by simpa using both 0 1)

def onSet (a : Fin n → Form) (I : Set (Fin n)) : Submodule ℂ Quad where
  carrier := {Q | Sym Q ∧ ∀ i ∈ I, a i (Q (a i)) = 0}
  zero_mem' := ⟨symmetric.zero_mem,by simp⟩
  add_mem' {Q W} h k := ⟨symmetric.add_mem h.1 k.1,fun i hi => by
    rw [LinearMap.add_apply,map_add,h.2 i hi,k.2 i hi,add_zero]⟩
  smul_mem' t Q h := ⟨symmetric.smul_mem t h.1,fun i hi => by
    rw [LinearMap.smul_apply,map_smul,h.2 i hi,smul_zero]⟩

def visible (W : Submodule ℂ (Words n)) : Set (Fin n) := {i | ∃ w ∈ W, w i ≠ 0}

abbrev allRelations (r : Radial n) (b : V) := onSet (reads r b) (visible (r.thin b))

theorem Good.respects_all (a : Good r b) (m : B ∈ r.onPlane b) :
    respects (allRelations r b) r b B := by
  refine ⟨fun _ h => h.1,?_⟩
  intro Q h i hi
  by_cases e : r.F.left i r.X = 0
  · exact r.panel_off a.cov _ _ i e
  have u := r.onPlane_iff.mp m
  have mem : send r.F r.X B.val ∈ r.thin b := by
    refine ⟨⟨_,r.pair_le B.property,rfl⟩,?_⟩
    change vecMul b (r.splitWord (send r.F r.X B.val)) = 0
    rw [r.splitWord_eq,u.1]
  exact h.2 i ⟨_,mem,mul_ne_zero e hi⟩

theorem Good.unique (a : Good r b) (t : Travels r b r.simult) :
    finrank ℂ (allRelations r b) ≤ 1 := a.one_relation t fun _ m => a.respects_all m

end Rank41.Extn

#print axioms Rank41.Extn.Good.two_relations
#print axioms Rank41.Extn.Good.unique
