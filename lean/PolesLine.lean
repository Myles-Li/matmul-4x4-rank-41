import PolesColor

/-! # Choosing the line with a prescribed finite set of exclusions -/

noncomputable section
namespace Rank41.Poles
open Module Matrix Rank41.Incidence Radial Motion Extn
variable {n : ℕ} {r : Radial n}


open Pencil Restriction

structure Line (r : Radial n) (a b z : V) : Prop where
  sharp : Sharp r.F z
  nz : z ≠ 0
  yz : r.y ⬝ᵥ z = 0
  bz : b ⬝ᵥ z = 0
  az : a ⬝ᵥ z = 0
  free : FreeRow r.y b
  tr : normalPair r.y b a
  ent : Entire r b
  move : ∀ t : ℂ, Entire r (a + t • b)
  mobile : r.Mobile b
  separation : Distinct (deltas r) a b

theorem marks {ι : Type} [Finite ι] (h : initial r.F r.y) (W : ι → Submodule ℂ V)
    (ok : ∀ i, ¬ perp r.y ≤ W i) :
    ∃ P, General P ∧ ∀ b : V, P b → ∃ Q, General Q ∧ ∀ a : V, Q a →
      ∃ z, Sharp r.F z ∧ z ≠ 0 ∧ r.y ⬝ᵥ z = 0 ∧ b ⬝ᵥ z = 0 ∧
        a ⬝ᵥ z = 0 ∧ ∀ i, z ∉ W i := by
  let D := perp r.y
  have d : finrank ℂ D = 3 := perp_dim r.g.toFrame.right_ne
  let H : Option ι → Submodule ℂ V
    | none => ⊥
    | some i => W i
  have k (i : Option ι) : ¬D ≤ H i := by
    cases i with
    | some i => exact ok i
    | none =>
      change ¬D ≤ ⊥
      intro e
      rw [bot_unique e,finrank_bot] at d
      contradiction
  have g : General (Sharp r.F) := rank_general (Cub.reads r.F)
  obtain ⟨z,m,q,x⟩ := avoid_in g h.some H k
  have z' : z ≠ 0 := fun e => x none (e ▸ Submodule.zero_mem _)
  obtain ⟨P,p,high⟩ := restrict_general
    (g.avoid H (fun i e => k i (by rw [e]; exact le_top)))
    (show 2 ≤ finrank ℂ D by omega) ⟨z,m,⟨q,x⟩,z'⟩
  refine ⟨P,p,?_⟩
  intro b hb
  have u := off_dim D b
  have l : 2 ≤ finrank ℂ (D ⊓ perp b : Submodule ℂ V) := by
    by_cases nb : b = 0
    · have e : perp b = ⊤ := top_unique fun v _ => by
        change b ⬝ᵥ v = 0
        rw [nb,zero_dotProduct]
      rw [e,inf_top_eq,d]; decide
    have t := u nb
    rw [d] at t
    exact Nat.le_of_succ_le_succ t
  obtain ⟨Q,gQ,lQ⟩ := restrict_general
    (g.avoid H (fun i e => k i (by rw [e]; exact le_top))) l (high b hb)
  refine ⟨Q,gQ,?_⟩
  intro a ha
  obtain ⟨v,hv,⟨f,n⟩,nv⟩ := lQ a ha
  exact ⟨v,f,nv,hv.1.1,hv.1.2,hv.2,fun i => n (some i)⟩

theorem choose_line {ι : Type} [Finite ι] (g : r.Covered) (p : ¬r.HasPair)
    (h : initial r.F r.y) (W : ι → Submodule ℂ V) (ok : ∀ i, ¬ perp r.y ≤ W i) :
    ∃ b Q, General Q ∧ ∀ a, Q a → ∃ z, Line r a b z ∧ ∀ i, z ∉ W i := by
  classical
  obtain ⟨P,hP,high⟩ := marks h W ok
  let I := {s : Set (Fin n) // ∃ b, hasNormal r s b}
  choose q hq using fun s : I => s.property
  let S : Option I → Submodule ℂ V
    | none => ray r.y
    | some i => normalSpace r.y (q i)
  have d (i) : finrank ℂ (S i) ≤ 2 := by
    cases i with
    | none => exact (dim_ray _).trans (by decide)
    | some i => exact dim_plane _ _
  obtain ⟨Q₀,h₀,hit⟩ := avoid_readings (deltas r) hP
  obtain ⟨b,⟨hb,mb⟩,mob⟩ := r.choose_mobile (h₀.avoid S (fun i e => by
    have l := d i
    rw [e,finrank_top,dimV] at l
    contradiction))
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
  refine ⟨b,_,h₁.avoid T nT,?_⟩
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

namespace Line
variable {a b z : V} (l : Line r a b z)
include l

theorem free_at (t : ℂ) : FreeRow r.y (a + t • b) := by
  obtain ⟨w,m,x,y⟩ := l.tr
  exact ⟨w,m,by rwa [add_dotProduct,smul_dotProduct,x,smul_zero,add_zero]⟩

theorem zero_at (t : ℂ) : (a+t • b) ⬝ᵥ z = 0 := by
  rw [add_dotProduct,smul_dotProduct,l.az,l.bz,smul_zero,add_zero]

end Line

end Rank41.Poles

#print axioms Rank41.Poles.marks
#print axioms Rank41.Poles.choose_line

