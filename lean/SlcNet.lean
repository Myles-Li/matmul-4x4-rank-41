import SlcScalar
import TwvLoss

/-! # The three-dimensional stable subspace in a four by four pencil -/

noncomputable section
namespace Rank41.Slc
open Module Matrix Rank41.Incidence Motion Extn Filter Radial Pencil

variable {X Y : Type} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    [AddCommGroup Y] [Module ℂ Y] [FiniteDimensional ℂ Y]

structure Net (X Y : Type) [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    [AddCommGroup Y] [Module ℂ Y] [FiniteDimensional ℂ Y] where
  A : V →ₗ[ℂ] X →ₗ[ℂ] Y
  b : V
  y : V
  u : X
  G : Y →ₗ[ℂ] X
  size : finrank ℂ X ≤ 4
  equal : finrank ℂ X = finrank ℂ Y
  free : FreeRow y b
  yn : y ≠ 0
  null : A y = 0
  nonzero : u ≠ 0
  base : LinearMap.ker (A b) = line u
  sec : ∀ v ∈ LinearMap.range (A b), A b (G v) = v
  full : (⨆ c, LinearMap.range (A c)) = ⊤
  singular : ∀ c, ¬ Function.Injective (A c)
  high : ∀ x, x ≠ 0 → 2 ≤ rk (A.flip x)
  small : ∀ L : Submodule ℂ X, ∀ S : Submodule ℂ Y, finrank ℂ S ≤ 2 →
    (∀ c, L ≤ S.comap (A c)) → finrank ℂ L ≤ 2

namespace Net
variable (p : Net X Y)

abbrev B := p.A p.b
abbrev U := LinearMap.range p.B
abbrev x := p.A.flip p.u

theorem bu : p.B p.u = 0 :=
  LinearMap.mem_ker.mp (show p.u ∈ LinearMap.ker p.B by
    rw [B,p.base]; exact Submodule.mem_span_singleton_self _)

theorem codim : finrank ℂ (Y ⧸ p.U) = 1 := by
  have a := p.U.finrank_quotient_add_finrank
  have h := (p.A p.b).finrank_range_add_finrank_ker
  rw [p.base,finrank_span_singleton p.nonzero,p.equal] at h
  unfold U B at a ⊢
  omega

theorem xdim : rk p.x = 2 := by
  have l : normalSpace p.y p.b ≤ LinearMap.ker p.x :=
    sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr (show p.A p.y p.u = 0 by
      rw [p.null,LinearMap.zero_apply])) ((Submodule.span_singleton_le_iff_mem _ _).mpr p.bu)
  have a := Submodule.finrank_mono l
  rw [dim_normalSpace p.yn p.free] at a
  have h := p.x.finrank_range_add_finrank_ker
  rw [dimV] at h
  have d : 2 ≤ rk p.x := p.high _ p.nonzero
  unfold rk at *
  omega

theorem stable_at (c : V) :
    ∃ L : Submodule ℂ X, p.u ∈ L ∧ ∀ v ∈ L, p.A c v ∈ L.map p.B := by
  apply stable _ p.nonzero p.base
  intro t
  rw [← map_smul,← map_sub]
  exact p.singular _

theorem xm (c : V) : p.x c ∈ p.U := by
  obtain ⟨L,hu,h⟩ := p.stable_at c
  obtain ⟨z,_,e⟩ := h _ hu
  exact ⟨z,e⟩

theorem outside : ∃ w : X, ∃ c : V, p.A c w ∉ p.U := by
  by_contra! h
  have top : (⊤ : Submodule ℂ Y) ≤ p.U := by
    rw [← p.full]
    exact iSup_le fun c _ m => by obtain ⟨w,rfl⟩ := m; exact h w c
  have q := p.U.finrank_quotient_add_finrank
  have d := congrArg (fun W : Submodule ℂ Y => finrank ℂ W) (top_unique top)
  simp only [finrank_top] at d
  have e := p.codim
  omega

def Big (c : V) : Prop :=
  p.x c ≠ 0 ∧ p.A c (p.G (p.x c)) ∉ line (p.x c) ∧ ∃ z, p.A c z ∉ p.U

theorem big_at {c : V} (h : p.Big c) :
    finrank ℂ X = 4 ∧
    ∃ L : Submodule ℂ X, p.u ∈ L ∧ (∀ v ∈ L, p.A c v ∈ L.map p.B) ∧
      (∀ v, p.A c v ∈ p.U → v ∈ L) ∧ finrank ℂ (L.map p.B) = 2 := by
  obtain ⟨nx,mz,w,nw⟩ := h
  obtain ⟨L,hu,a⟩ := p.stable_at c
  let T := p.U.comap (p.A c)
  have ne : T ≠ ⊤ := fun e => nw (show w ∈ T by rw [e]; trivial)
  have le : L ≤ T := by
    intro v hv
    obtain ⟨z,_,e⟩ := a v hv
    exact ⟨z,e⟩
  have mx : p.x c ∈ L.map p.B := a _ hu
  have mk : LinearMap.ker p.B ≤ L := by
    rw [B,p.base]
    exact (Submodule.span_singleton_le_iff_mem _ _).mpr hu
  have z := sec_mem p.sec mk mx
  have d := two_in_map p.nonzero hu p.bu nx mz mx (a _ z)
  have q := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr ne)
  rw [finrank_top] at q
  have v := Submodule.finrank_mono le
  have s := p.size
  have eq := Submodule.eq_of_le_of_finrank_le le (by omega)
  refine ⟨by omega,L,hu,a,fun _ m => eq.ge m,?_⟩
  have j : line (p.x c) < L.map p.B := lt_of_le_of_ne
    ((Submodule.span_singleton_le_iff_mem _ _).mpr mx) (fun e => mz (e.ge (a _ z)))
  have f := Submodule.finrank_lt_finrank_of_lt j
  rw [finrank_span_singleton nx] at f
  have k := (p.B.domRestrict L).finrank_range_add_finrank_ker
  have e : LinearMap.range (p.B.domRestrict L) = L.map p.B := by
    rw [LinearMap.domRestrict,LinearMap.range_comp,Submodule.range_subtype]
  rw [e] at k
  have l : line (⟨p.u,hu⟩ : L) ≤ LinearMap.ker (p.B.domRestrict L) :=
    (Submodule.span_singleton_le_iff_mem _ _).mpr p.bu
  have t := Submodule.finrank_mono l
  rw [finrank_span_singleton (show (⟨p.u,hu⟩ : L) ≠ 0 from fun h =>
    p.nonzero (congrArg Subtype.val h))] at t
  omega

theorem common {c : V} (h : p.Big c) :
    ∃ z, p.B z ≠ 0 ∧ ∀ d, p.A d z ∈ p.U := by
  obtain ⟨a,ha⟩ := Twv.extend_ray _ 2 (dim_normalSpace p.yn p.free).ge (by decide)
  obtain ⟨b,hb⟩ := Twv.extend_ray _ 3 ha (by decide)
  let T := (p.U.mkQ.comp (p.A a)).prod (p.U.mkQ.comp (p.A b))
  have d := T.finrank_range_add_finrank_ker
  have l : rk T ≤ 2 := (LinearMap.range T).finrank_le.trans (by
    rw [finrank_prod,p.codim])
  obtain ⟨z,hz,nz⟩ : ∃ z ∈ LinearMap.ker T, p.B z ≠ 0 := by
    by_contra! bad
    have e : LinearMap.ker T ≤ LinearMap.ker p.B := fun z hz => bad z hz
    have k := Submodule.finrank_mono e
    rw [B,p.base,finrank_span_singleton p.nonzero] at k
    have e := (p.big_at h).1
    unfold rk at l
    omega
  have al : p.A a z ∈ p.U := (Submodule.Quotient.mk_eq_zero _).mp
    (congrArg Prod.fst (LinearMap.mem_ker.mp hz))
  have bl : p.A b z ∈ p.U := (Submodule.Quotient.mk_eq_zero _).mp
    (congrArg Prod.snd (LinearMap.mem_ker.mp hz))
  let S := p.U.comap (p.A.flip z)
  have incl (v : V) (hv : p.A v z ∈ p.U) : ray v ≤ S :=
    (Submodule.span_singleton_le_iff_mem _ _).mpr hv
  have e : normalSpace p.y p.b ⊔ ray a ⊔ ray b ≤ S :=
    sup_le (sup_le (sup_le (incl _ (by rw [p.null,LinearMap.zero_apply]; exact p.U.zero_mem))
      (incl _ ⟨z,rfl⟩)) (incl _ al)) (incl _ bl)
  have top := Submodule.eq_of_le_of_finrank_le (show S ≤ ⊤ from le_top) (by
    rw [finrank_top,dimV]
    exact hb.trans (Submodule.finrank_mono e))
  exact ⟨z,nz,fun d => show d ∈ S by rw [top]; trivial⟩

end Net
end Rank41.Slc

#print axioms Rank41.Slc.Net.common
#print axioms Rank41.Slc.Net.big_at
