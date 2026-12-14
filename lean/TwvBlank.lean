import TwvSignal
import TwvLayerRanks

/-! # The common correction kernel and its compatible tensors -/

noncomputable section
namespace Rank41.Twv
open Module Matrix Rank41.Incidence Rank41.Radial
variable {n : ℕ} {r : Radial n}


namespace Frame
variable (t : Frame r)

theorem signal_zero (cl : t.Closed) {f : TestForm} (p : Separates t.live f)
    {s : Datum n} (h : s ∈ t.sliceSpace) :
    signal n f s = 0 ↔ ∀ c, pulse n c s = 0 := by
  constructor
  · intro e c
    apply p _ (cl _ h c)
    rw [← signal_dot,e,dotProduct_zero]
  intro e
  funext i
  change f (pulse n (Pi.single i 1) s) = 0
  rw [e,map_zero]

theorem signal_ker (two : r.I.card = 2) (cl : t.Closed)
    {f : TestForm} (p : Separates t.live f) :
    t.sliceSpace ⊓ LinearMap.ker (signal n f) = t.nullRows.map t.base := by
  apply le_antisymm
  · rintro s ⟨h,z⟩
    have q := (t.signal_zero cl p h).mp z
    obtain ⟨u,rfl⟩ := t.exact_base two ((t.slice_iff _).mp h).1 (q r.y)
    refine ⟨u,(t.null_iff _).mpr ?_,rfl⟩
    intro c
    rw [← pulse_base,q]
  rintro _ ⟨u,h,rfl⟩
  have l := (t.base_mem _).mpr (t.piece_le (t.null_le h))
  exact ⟨l,(t.signal_zero cl p l).mpr (fun c => by rw [pulse_base]; exact (t.null_iff _).mp h c)⟩

def blank : Submodule ℂ (Tensor n) :=
  t.pool ⊓ ⨅ c, (t.nullRows.map t.base).comap (LinearMap.applyₗ c)

theorem blank_iff (T : Tensor n) :
    T ∈ t.blank ↔ T ∈ t.pool ∧ ∀ c, T c ∈ t.nullRows.map t.base := by
  simp only [blank,Submodule.mem_inf,Submodule.mem_iInf,Submodule.mem_comap]
  exact Iff.rfl

theorem shape_ker (two : r.I.card = 2) (cl : t.Closed)
    {f : TestForm} (p : Separates t.live f) :
    t.pool ⊓ LinearMap.ker (shape n f) = t.blank := by
  apply le_antisymm
  · rintro T ⟨h,z⟩
    rw [t.blank_iff]
    refine ⟨h,?_⟩
    intro c
    rw [← t.signal_ker two cl p]
    exact ⟨((t.pool_iff T).mp h).2 c,LinearMap.congr_fun (show shape n f T = 0 from z) c⟩
  intro T h
  obtain ⟨m,d⟩ := (t.blank_iff T).mp h
  refine ⟨m,?_⟩
  change shape n f T = 0
  apply LinearMap.ext
  intro c
  have e := d c
  rw [← t.signal_ker two cl p] at e
  exact e.2

theorem dim_signal (two : r.I.card = 2) (cl : t.Closed)
    {f : TestForm} (p : Separates t.live f) :
    finrank ℂ (t.sliceSpace.map (signal n f)) + finrank ℂ t.nullRows =
      finrank ℂ t.sliceSpace := by
  have h := balance t.sliceSpace (signal n f)
  rwa [t.signal_ker two cl p,mono_dim _ t.base_inj] at h

theorem dim_shape (two : r.I.card = 2) (cl : t.Closed)
    {f : TestForm} (p : Separates t.live f) :
    finrank ℂ (t.pool.map (shape n f)) + finrank ℂ t.blank = finrank ℂ t.pool := by
  let _ := tensor_finite (n := n)
  have h := balance t.pool (shape n f)
  rwa [t.shape_ker two cl p] at h

end Frame

end Rank41.Twv

#print axioms Rank41.Twv.Frame.signal_ker
#print axioms Rank41.Twv.Frame.shape_ker
#print axioms Rank41.Twv.Frame.dim_signal
#print axioms Rank41.Twv.Frame.dim_shape
