import TwvFrame
import LastAxis

/-! # The column exclusion gives a nonsingular slice in size two -/

noncomputable section
namespace Rank41.Twv
open Module Matrix Rank41.Incidence Rank41.Radial
variable {n : ℕ} {r : Radial n}


theorem grid_rank (s : ¬ r.HasPair) {u : r.pairSpace} (nu : u ≠ 0) :
    2 ≤ rk (r.pairedGrid u) := by
  by_contra! h
  obtain ⟨v,nv⟩ : ∃ v : V, u.val *ᵥ v ≠ 0 := by
    by_contra! bad
    exact nu (Subtype.ext (Matrix.mulVec_injective (funext fun v =>
      (bad v).trans (zero_mulVec v).symm)))
  let z : perp r.y := ⟨u.val *ᵥ v, hitsY (r.pair_le u.property) v⟩
  have nz : z ≠ 0 := fun e => nv (congrArg Subtype.val e)
  obtain ⟨a,ha⟩ := normalized_dot (show z.val ≠ 0 from nv)
  let ℓ : r.E → ℂ := fun w => w.val.1 ⬝ᵥ v
  have score (c : V) : ℓ (r.pairedGrid u c) = z.val ⬝ᵥ c := by
    change vecMul c u.val ⬝ᵥ v = (u.val *ᵥ v) ⬝ᵥ c
    rw [dotProduct_comm _ c,dotProduct_mulVec]
  let w := r.pairedGrid u a
  have hw : ℓ w = 1 := (score a).trans ha
  have nw : w ≠ 0 := by
    intro e
    rw [e] at hw
    exact zero_ne_one ((show ℓ 0 = 0 from zero_dotProduct v).symm.trans hw)
  have eq : Submodule.span ℂ {w} = LinearMap.range (r.pairedGrid u) :=
    Submodule.eq_of_le_of_finrank_le
      ((Submodule.span_singleton_le_iff_mem _ _).mpr ⟨a,rfl⟩)
      (by rw [finrank_span_singleton nw]; exact Nat.le_of_lt_succ h)
  have coeff (c : V) : r.pairedGrid u c = (z.val ⬝ᵥ c) • w := by
    obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp
      (show r.pairedGrid u c ∈ Submodule.span ℂ {w} from eq.symm ▸
       (show r.pairedGrid u c ∈ LinearMap.range (r.pairedGrid u) from ⟨c,rfl⟩))
    have e := score c
    rw [← ht] at e
    change t • w.val.1 ⬝ᵥ v = _ at e
    rw [smul_dotProduct,show w.val.1 ⬝ᵥ v = 1 from hw,smul_eq_mul,mul_one] at e
    exact ht.symm.trans (congrArg (fun z : ℂ => z • w) e)
  have cut : r.cut z w = 0 := by
    rw [cut,LinearMap.comp_apply,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    exact ⟨u,funext fun i => coeff (r.basis i).val⟩
  exact s ⟨z,_,_,nz,r.first_ne nz nw cut,r.cut_zero cut⟩

theorem normalize_two (cov : r.Covered) (h : finrank ℂ r.simult = 12)
    (s : ¬ r.HasPair) (f : finrank ℂ r.pairSpace = 2) (e : finrank ℂ r.E = 2)
    {P : V → Prop} (p : Motion.General P) :
    ∃ t : Frame r, P t.b := by
  obtain ⟨b,hb,k⟩ := Motion.peak p r.pairedGrid.flip
    (fun _ : Unit => (⊤ : Submodule ℂ r.pairSpace))
  have inj : Function.Injective (r.slice b) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro u hu
    by_contra nu
    have le : LinearMap.range (r.pairedGrid u) ≤ LinearMap.range (r.slice b) := by
      rintro _ ⟨c,rfl⟩
      obtain ⟨v,_,ev⟩ := k () u trivial hu c
      exact ⟨v,ev⟩
    have l := (grid_rank s nu).trans (Submodule.finrank_mono le)
    have d := (r.slice b).finrank_range_add_finrank_ker
    have t := Submodule.finrank_mono
      (show Submodule.span ℂ {u} ≤ LinearMap.ker (r.slice b) from
        (Submodule.span_singleton_le_iff_mem _ _).mpr hu)
    rw [finrank_span_singleton nu] at t
    omega
  have onto := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f.trans e.symm)).mp inj
  exact ⟨⟨cov,h,b,inj,onto⟩,hb⟩

end Rank41.Twv

#print axioms Rank41.Twv.grid_rank
#print axioms Rank41.Twv.normalize_two
