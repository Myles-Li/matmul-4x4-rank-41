import ExtraFlat

/-! # Uniqueness through all special points of a transverse line -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter

open Poles
variable {r : Radial 40} {s : Split r} {b : V} {B : r.pairSpace} {J : Finset (Fin 40)}


open Minor
variable {z : V}

theorem one_guard (l : Extn.Form)
    (guard : ∀ Q : Extn.Quad, Extn.Sym Q → sumQuad (sample r b) Q = 0 → l (Q l) = 0 → Q = 0) :
    Near r b := by
  let U := panelSpace ⊓ LinearMap.ker (sumQuad (sample r b))
  let L := l.comp (LinearMap.applyₗ l)
  have sym : panelSpace ≤ symmetric := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact sym_blend _ _
  have h : U ⊓ LinearMap.ker L = ⊥ :=
    bot_unique (fun Q m => (show Q = 0 from guard Q (sym m.1.1) m.1.2 m.2))
  have q := Twv.balance U L
  rw [h,finrank_bot,add_zero] at q
  exact q.ge.trans ((U.map L).finrank_le.trans (finrank_self ℂ).le)

theorem Trial.near (a : Trial r s) (m : B ∈ r.onPlane b)
    (nB : B ≠ 0) (inj : Function.Injective (r.shot b B))
    (travel : ∀ c, ∃ C, r.slice b C + r.slice c B = 0) : Near r b := by
  have g := a.g.cov
  by_cases h : s.coefficient b B = 0
  · obtain ⟨l,u,M,k,o⟩ := choose_form _ (a.ready b)
    apply one_guard l
    intro Q q z t
    refine s.end_zero g m nB inj q z ?_ (by rw [h,LinearMap.zero_apply])
    intro i
    apply Matrix.vecMul_injective
    funext c
    obtain ⟨C,e⟩ := travel c
    simp only [vecMul_zero]
    exact s.flat g m h k o (start_on g e) q (full_fit g z) t i
  apply one_guard (s.coefficient b B)
  intro Q q z t
  refine s.end_zero g m nB inj q z ?_ t
  intro i
  apply Matrix.vecMul_injective
  funext c
  obtain ⟨C,e⟩ := travel c
  simp only [vecMul_zero]
  exact s.derivative g a.ready m h (start_on g e) q (full_fit g z) t i

theorem Guarded.unique (g : Guarded r s b z) (e : Entire r b)
    (m : B ∈ r.onPlane b) (nB : B ≠ 0)
    (travel : ∀ c, ∃ C, r.slice b C + r.slice c B = 0) :
    finrank ℂ (r.onPlane b) = 1 := by
  have inj := entire_inj e g.free
  have high := g.trial.near m nB (inj B m nB) travel
  have eq : r.onPlane b = line B := by
    apply le_antisymm _ ((Submodule.span_singleton_le_iff_mem _ _).mpr m)
    intro C h
    by_contra ne
    have nc : C ≠ 0 := fun w => ne (w ▸ Submodule.zero_mem _)
    apply g.clash high m h
    refine ⟨inj _ m nB,inj _ h nc,?_⟩
    intro t x k
    have a : C - t • B ≠ 0 :=
      fun y => ne (Submodule.mem_span_singleton.mpr ⟨_,(sub_eq_zero.mp y).symm⟩)
    apply inj _ ((r.onPlane _).sub_mem h ((r.onPlane _).smul_mem _ m)) a
    rw [map_zero,shot_apply,Submodule.coe_sub,Submodule.coe_smul,map_sub,map_smul]
    exact sub_eq_zero.mpr k
  rw [eq]
  exact finrank_span_singleton nB

end Rank41.Extra

#print axioms Rank41.Extra.Trial.near
#print axioms Rank41.Extra.Guarded.unique
