import ExtnFactors
import ExtnWedge
import TwvPair

/-! # Stable subspaces of a singular slice pencil -/

noncomputable section
namespace Rank41.Slc
open Module Matrix Rank41.Incidence Motion Extn Filter

variable {X Y : Type} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    [AddCommGroup Y] [Module ℂ Y]

theorem stable {B C : X →ₗ[ℂ] Y} (h : ∀ t : ℂ, ¬ Function.Injective (C - t • B))
    {u : X} (_n : u ≠ 0) (k : LinearMap.ker B = line u) :
    ∃ L : Submodule ℂ X, u ∈ L ∧ ∀ v ∈ L, C v ∈ L.map B := by
  let L := ⨆ t : ℂ, LinearMap.ker (C - t • B)
  have sub : L ≤ (L.map B).comap C := by
    apply iSup_le
    intro t x e
    have m : x ∈ L := le_iSup (fun s : ℂ => LinearMap.ker (C - s • B)) t e
    refine ⟨t • x,L.smul_mem _ m,?_⟩
    rw [map_smul]
    exact (sub_eq_zero.mp e).symm
  refine ⟨L,?_,fun _ m => sub m⟩
  by_contra bad
  have inj : Function.Injective (B.domRestrict L) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v e
    have a : v.val ∈ LinearMap.ker B := e
    obtain ⟨t,q⟩ := Submodule.mem_span_singleton.mp (k ▸ a : v.val ∈ line u)
    by_cases nt : t = 0
    · exact Subtype.ext (by rw [← q,nt,zero_smul]; rfl)
    exact False.elim (bad ((L.smul_mem_iff nt).mp (q.symm ▸ v.property)))
  obtain ⟨t,ht⟩ := (keep_injective _ (C.domRestrict L) inj).exists
  apply h t
  apply (injective_iff_map_eq_zero _).mpr
  intro x e
  have m : x ∈ L := le_iSup (fun s : ℂ => LinearMap.ker (C - s • B)) t e
  have a : (⟨x,m⟩ : L) = 0 := ht (e.trans (map_zero _).symm)
  exact congrArg Subtype.val a

omit [FiniteDimensional ℂ X] in
theorem choose_section (B : X →ₗ[ℂ] Y) :
    ∃ G : Y →ₗ[ℂ] X, ∀ y ∈ LinearMap.range B, B (G y) = y := by
  obtain ⟨s,e⟩ := B.rangeRestrict.exists_rightInverse_of_surjective B.range_rangeRestrict
  obtain ⟨G,k⟩ := s.exists_extend
  refine ⟨G,fun y m => ?_⟩
  have z : G y = s ⟨y,m⟩ := LinearMap.congr_fun k ⟨y,m⟩
  rw [z]
  exact congrArg Subtype.val (LinearMap.congr_fun e ⟨y,m⟩)

omit [FiniteDimensional ℂ X] in
theorem sec_mem {B : X →ₗ[ℂ] Y} {G : Y →ₗ[ℂ] X}
    (hg : ∀ y ∈ LinearMap.range B, B (G y) = y)
    {L : Submodule ℂ X} (h : LinearMap.ker B ≤ L) {z : Y} (hz : z ∈ L.map B) :
    G z ∈ L := by
  obtain ⟨x,hx,rfl⟩ := hz
  have k : G (B x) - x ∈ LinearMap.ker B := by
    rw [LinearMap.mem_ker,map_sub,hg _ ⟨x,rfl⟩,sub_self]
  exact (L.sub_mem_iff_left hx).mp (h k)

omit [FiniteDimensional ℂ X] in
theorem generic_independent {x z : ℂ → Y}
    (hx : Curve x) (hz : Curve z) {a : ℂ} (n : x a ≠ 0) (m : z a ∉ line (x a)) :
    ∀ᶠ t in cofinite, x t ≠ 0 ∧ z t ∉ line (x t) := by
  obtain ⟨f,hf⟩ := separate n
  have g : Curve (fun t => f (x t) • z t - f (z t) • x t) :=
    ((hx.map f).smul hz).sub ((hz.map f).smul hx)
  have e : f (x a) • z a - f (z a) • x a ≠ 0 := by
    intro eq
    exact m (((line (x a)).smul_mem_iff hf).mp
      (Submodule.mem_span_singleton.mpr ⟨_,(sub_eq_zero.mp eq).symm⟩))
  filter_upwards [hx.generic_ne n,g.generic_ne (a := a) e] with t ht ne
  refine ⟨ht,?_⟩
  intro p
  obtain ⟨b,q⟩ := Submodule.mem_span_singleton.mp p
  exact ne (by rw [← q,map_smul,smul_eq_mul,smul_smul,mul_comm,sub_self])

theorem two_in_map {B : X →ₗ[ℂ] Y} {L : Submodule ℂ X} {u : X}
    (nu : u ≠ 0) (hu : u ∈ L) (bu : B u = 0) {x z : Y}
    (nx : x ≠ 0) (mz : z ∉ line x) (hx : x ∈ L.map B) (hz : z ∈ L.map B) :
    3 ≤ finrank ℂ L := by
  have l : line x < L.map B := lt_of_le_of_ne
    ((Submodule.span_singleton_le_iff_mem _ _).mpr hx) (fun e => mz (e ▸ hz))
  have d := Submodule.finrank_lt_finrank_of_lt l
  rw [finrank_span_singleton nx] at d
  have a := (B.domRestrict L).finrank_range_add_finrank_ker
  have e : LinearMap.range (B.domRestrict L) = L.map B := by
    rw [LinearMap.domRestrict,LinearMap.range_comp,Submodule.range_subtype]
  rw [e] at a
  have h : line (⟨u,hu⟩ : L) ≤ LinearMap.ker (B.domRestrict L) :=
    (Submodule.span_singleton_le_iff_mem _ _).mpr bu
  have t := Submodule.finrank_mono h
  rw [finrank_span_singleton (show (⟨u,hu⟩ : L) ≠ 0 from fun k =>
    nu (congrArg Subtype.val k))] at t
  omega

end Rank41.Slc

#print axioms Rank41.Slc.stable
#print axioms Rank41.Slc.generic_independent
#print axioms Rank41.Slc.two_in_map
