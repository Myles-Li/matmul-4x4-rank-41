import ExtraNear

/-! # A transverse line whose direction obeys supplementary conditions -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter

open Poles
variable {r : Radial 40} {s : Split r} {b : V} {B : r.pairSpace} {J : Finset (Fin 40)}


theorem with_mobile {P : V → Prop} (a : Trial r s) (p : General P) :
    ∃ b, P b ∧ Point r s b ∧ r.Mobile b := by
  obtain ⟨Q,q,k⟩ := peak_general p r.family r.supported
  obtain ⟨b,m,t⟩ := Split.point_in a.g.cov a.no a.ready a.more a.fa q
  obtain ⟨pb,q⟩ := k _ m
  refine ⟨b,pb,t,?_⟩
  intro B h c
  let s := {k | r.F.right k B.val = 0}
  obtain ⟨u,mu,e⟩ := q s B (fun _ a => a) h c
  refine ⟨-u,?_,?_⟩
  · intro k hk
    have z : r.F.right k u.val = 0 := mu k hk
    rw [Submodule.coe_neg,map_neg,z,neg_zero]
  · intro t
    apply (Submodule.Quotient.mk_eq_zero r.realWords).mp
    change r.realWords.mkQ (_ + _) = 0
    rw [map_add,shot_family,map_neg,e,LinearMap.neg_apply,family_apply,neg_add_cancel]

theorem Trial.choose_line {ι : Type} [Finite ι] (trial : Trial r s)
    {R : V → Prop} (pr : General R) (W : ι → Submodule ℂ V) (ok : ∀ i, ¬ perp r.y ≤ W i) :
    ∃ b Q, R b ∧ Point r s b ∧ General Q ∧ ∀ a, Q a → ∃ z, Line r a b z ∧ ∀ i, z ∉ W i := by
  classical
  have g := trial.g.cov
  have p := trial.no
  have h := trial.init
  obtain ⟨P,hP,high⟩ := marks h W ok
  let I := {s : Set (Fin 40) // ∃ b, hasNormal r s b}
  choose q hq using fun s : I => s.property
  let S : Option I → Submodule ℂ V
    | none => ray r.y
    | some i => normalSpace r.y (q i)
  have d (i) : finrank ℂ (S i) ≤ 2 := by
    cases i with
    | none => exact (dim_ray _).trans (by decide)
    | some i => exact dim_plane _ _
  obtain ⟨Q₀,h₀,hit⟩ := avoid_readings (deltas r) hP
  obtain ⟨b,⟨rb,hb,mb⟩,pt,mob⟩ := with_mobile trial (joint_general pr (h₀.avoid S (fun i e => by
    have l := d i
    rw [e,finrank_top,dimV] at l
    contradiction)))
  let T (i) := S i ⊔ ray b
  have nT (i) : T i ≠ ⊤ := by
    intro e
    have l := ((S i).finrank_add_le_finrank_add_finrank (ray b)).trans
      (Nat.add_le_add (d i) (dim_ray _))
    change finrank ℂ (T i) ≤ 2 + 1 at l
    rw [e,finrank_top,dimV] at l
    contradiction
  have k (w : V) (mw : ∀ i, w ∉ S i) : Entire r w := by
    intro M nm B nb hB e
    let j : I := ⟨_,lost_support r g nm nb e⟩
    exact nb (transverse_zero r p (hq j).1 (normal_iff.mpr (mw (some j))) ((hq j).2 B rfl) hB)
  obtain ⟨Q,gQ,hQ⟩ := high b (hit b hb).1
  obtain ⟨Q₁,h₁,sep⟩ := avoid_readings (mixed (deltas r) b) gQ
  refine ⟨b,_,rb,pt,h₁.avoid T nT,?_⟩
  rintro a ⟨ha,ma⟩
  obtain ⟨z,x,y,l,u,v,c⟩ := hQ _ (sep _ ha).1
  refine ⟨z,⟨x,y,l,u,v,free_row_iff.mpr (mb none),normal_iff.mpr (ma none),k b mb,?_,mob,⟨(hit _ hb).2,(sep _ ha).2⟩⟩,c⟩
  intro t
  apply k
  intro i m
  have n : t • b ∈ ray b := Submodule.mem_span_singleton.mpr ⟨_,rfl⟩
  exact ma i (by
    have l : (a + t • b) - t • b ∈ T i := (T i).sub_mem (Submodule.mem_sup_left m)
      (Submodule.mem_sup_right n)
    rwa [add_sub_cancel_right] at l)


end Rank41.Extra

#print axioms Rank41.Extra.Trial.choose_line
