import TenPolar

/-! # Dual coordinates for a system with two projections -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r}


structure Chart (t : Twv.Frame r) extends System t where
  eligible : Eligible (entries r.A) (entries r.N)
  f : TestForm
  j : TestForm
  joint : Joint t f j

theorem System.chart (g : System t) (e : Eligible (entries r.A) (entries r.N)) :
    Nonempty (Chart t) := by
  let _ := Module.addCommMonoidToAddCommGroup ℂ (M := Bil)
  have z : t.live ≠ ⊥ := by intro k; have l := g.live; rw [k,finrank_bot] at l; contradiction
  obtain ⟨u,m,n⟩ := Submodule.exists_mem_ne_zero_of_ne_bot z
  obtain ⟨f,h,_⟩ := Submodule.exists_le_ker_of_notMem
    (show u ∉ (⊥ : Submodule ℂ Bil) from n)
  obtain ⟨j,p⟩ := g.companion ⟨u,m,h⟩
  exact ⟨⟨g,e,f,j,p⟩⟩

def linearDual := LinearEquiv.ofBijective vectors vectors_bij

namespace Chart
variable (d : Chart t)

def code : Datum 40 →ₗ[ℂ] FormsDual 1 :=
  linearDual.symm.toLinearMap.comp ((signal 40 d.f).prod (signal 40 d.j))

theorem coordinates (a : Datum 40) :
    vectors (d.code a) = (signal 40 d.f a,signal 40 d.j a) :=
  linearDual.apply_symm_apply _

theorem code_inj {s : Datum 40} (h : s ∈ t.sliceSpace) (z : d.code s = 0) :
    s = 0 := by
  have k := d.coordinates s
  rw [z,map_zero] at k
  exact d.joint_faith d.joint h (congrArg Prod.fst k.symm) (congrArg Prod.snd k.symm)

def rows : Submodule ℂ (FormsDual 1) := t.sliceSpace.map d.code

theorem dim_rows : finrank ℂ d.rows = 6 := by
  have z : t.sliceSpace ⊓ LinearMap.ker d.code = ⊥ :=
    bot_unique (fun _ h => d.code_inj h.1 h.2)
  have l := balance t.sliceSpace d.code
  rw [z,finrank_bot,add_zero,t.dim_slice d.two d.wide,← t.dim_piece,d.live,d.loss] at l
  exact l

def tensors : Submodule ℂ (FormsDual 2) :=
  (t.pool.map (LinearMap.compRight ℂ d.code)).comap (down 1)

theorem tensors_iff (w : FormsDual 2) :
    w ∈ d.tensors ↔ ∃ T ∈ t.pool, ∀ a, d.code (T a) = down 1 w a := by
  change (∃ T ∈ t.pool, d.code.comp T = down 1 w) ↔ _
  simp only [LinearMap.ext_iff,LinearMap.comp_apply]

theorem quadratic_of {T : Tensor 40} (h : T ∈ t.pool) :
    ∃ w : FormsDual 2, ∀ a, d.code (T a) = down 1 w a := by
  have u := ((t.pool_iff _).mp h).1
  obtain ⟨w,v⟩ := polar_bij.2
    (⟨_,symmetric d.f u⟩,⟨_,symmetric d.j u⟩)
  refine ⟨w,fun a => vectors_bij.1 ?_⟩
  rw [d.coordinates]
  exact Prod.ext (LinearMap.congr_fun (congrArg (fun x => x.1.val) v.symm) a)
    (LinearMap.congr_fun (congrArg (fun x => x.2.val) v.symm) a)

end Chart

end Rank41.Ten

#print axioms Rank41.Ten.System.chart
#print axioms Rank41.Ten.Chart.dim_rows
#print axioms Rank41.Ten.Chart.quadratic_of
