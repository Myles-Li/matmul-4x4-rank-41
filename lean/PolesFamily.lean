import PolesActual

/-! # A polynomial family of faithful words of degree at least three -/

noncomputable section
namespace Rank41.Poles
open Module Matrix Rank41.Incidence Radial Motion Extn
variable {n : ℕ} {r : Radial n}


open Pencil
structure Family (r : Radial n) where
  a : V
  b : V
  z : V
  u : ℂ → r.pairSpace
  v : r.pairSpace
  d : ℕ
  line : Line r a b z
  curve : Runs u d v
  degree : 3 ≤ d
  finite : ∀ t : ℂ, Contact r (a+t • b) (u t)
  inf : Contact r b v
  squares : ∀ t : ℂ, LinearIndependent ℂ (Poles.squares r (a+t • b))

theorem family_exists {ι : Type} [Finite ι] (size : n ≤ 40) (g : r.Covered)
    (sm : finrank ℂ r.simult = 12) (p : ¬r.HasPair)
    (large : finrank ℂ (actual r) < finrank ℂ r.pairSpace)
    (h : initial r.F r.y) (W : ι → Submodule ℂ V) (ok : ∀ i, ¬perp r.y ≤ W i) :
    ∃ f : Family r, ∀ i, f.z ∉ W i := by
  let : AddCommGroup (actual r) := Module.addCommMonoidToAddCommGroup ℂ
  obtain ⟨b,Q,hQ,high⟩ := choose_line g p h W ok
  obtain ⟨a,u,d,v,ha,w,nv,bv,nu,e,shift⟩ := moving_section (action r) large b hQ
  obtain ⟨z,l,avo⟩ := high a ha
  have k : v ∈ r.onPlane b := LinearMap.mem_ker.mpr (congrArg Subtype.val bv)
  have e' (t) : u t ∈ r.onPlane (a+t • b) :=
    LinearMap.mem_ker.mpr (congrArg Subtype.val (e t))
  have sh (t c) : ∃ x, r.slice (a+t • b) x + r.slice c (u t) = 0 := by
    obtain ⟨x,hx⟩ := shift t c
    exact ⟨x,congrArg Subtype.val hx⟩
  have inj := entire_inj l.ent l.free
  have m : Contact r b v := Contact.of_twelve g sm l.free k nv (inj _ k nv)
  have zf (t : ℂ) : Contact r (a+t • b) (u t) :=
    Contact.of_twelve g sm (l.free_at t) (e' t) (nu t)
      (entire_inj (l.move t) (l.free_at t) _ (e' t) (nu t))
  have db : finrank ℂ (LinearMap.ker (action r b)) = 1 := by
    rw [in_kernel]
    have j := Submodule.finrank_mono ((Submodule.span_singleton_le_iff_mem _ _).mpr k)
    rw [finrank_span_singleton nv] at j
    by_contra bad
    exact r.no_physical g (by omega) ⟨l.free,l.mobile,inj⟩ (by omega) k nv m.physical
  have dk (t : ℂ) : finrank ℂ (LinearMap.ker (action r a + t • action r b)) = 1 := by
    rw [← map_smul,← map_add,in_kernel]
    exact no_jump size l.sharp l.yz (l.zero_at t) g sm (l.free_at t) (l.move t)
      (e' t) (nu t) (sh t)
  have span := kernel_span (A := action r a) large w nv bv nu
    (fun t => by rw [← map_smul,← map_add,e]) db dk
  have j := scores_bound w
  rw [span,finrank_top] at j
  have four := actual_bound p large
  exact ⟨⟨a,b,z,u,v,d,l,w,by omega,zf,m,fun t => (zf t).all_independent sm (sh t)⟩,avo⟩

end Rank41.Poles

#print axioms Rank41.Poles.family_exists
