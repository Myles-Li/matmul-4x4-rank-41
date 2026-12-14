import SlopeIntersection

/-! # The two linear equations as a quotient space -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r} (d : Chart t)


namespace Chart

def signals : Submodule ℂ (V × V) :=
  t.sliceSpace.map ((signal 40 d.f).prod (signal 40 d.j))

theorem signals_dim : finrank ℂ d.signals = 6 := by
  have k : t.sliceSpace ⊓ LinearMap.ker ((signal 40 d.f).prod (signal 40 d.j)) = ⊥ := by
    apply bot_unique
    intro s h
    have v : (signal 40 d.f s,signal 40 d.j s) = (0,0) := h.2
    exact d.joint_faith d.joint h.1 (congrArg Prod.fst v) (congrArg Prod.snd v)
  have a := Twv.balance t.sliceSpace ((signal 40 d.f).prod (signal 40 d.j))
  rwa [k,finrank_bot,add_zero,t.dim_slice d.two d.wide,← t.dim_piece,d.live,d.loss] at a

abbrev Relations := (V × V) ⧸ d.signals

theorem relations_dim : finrank ℂ d.Relations = 2 := by
  have a := d.signals.finrank_quotient_add_finrank
  rw [d.signals_dim,finrank_prod,dimV] at a
  unfold Relations
  omega

def pencil (s : Two) : V →ₗ[ℂ] d.Relations := d.signals.mkQ.comp (along V s)

def Intact := ∀ s, s ≠ 0 → Function.Surjective (d.pencil s)

abbrev atSlope (a : ℂ) := d.pencil (1,a)

theorem slope_kernel (a : ℂ) : d.planeAt a = LinearMap.ker (d.atSlope a) := by
  ext u
  rw [d.planeAt_iff,LinearMap.mem_ker]
  change _ ↔ d.signals.mkQ ((1:ℂ) • u,a • u) = 0
  rw [one_smul,← LinearMap.mem_ker,Submodule.ker_mkQ]
  constructor
  · rintro ⟨s,h,f,j⟩
    exact ⟨s,h,Prod.ext f j⟩
  rintro ⟨s,h,e⟩
  exact ⟨_,h,congrArg Prod.fst e,congrArg Prod.snd e⟩

theorem slope_apply (a : ℂ) (x : V) :
    d.atSlope a x = d.signals.mkQ (x,a • x) := by
  change d.signals.mkQ ((1:ℂ) • x,a • x) = _
  rw [one_smul]

end Chart

end Rank41.Ten

#print axioms Rank41.Ten.Chart.slope_kernel
#print axioms Rank41.Ten.Chart.relations_dim
