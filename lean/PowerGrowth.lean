import FourChannels
import RadialGraph

/-! # A chain of four independent rows from a large graph -/

noncomputable section
namespace Rank41.Radial
open Module Matrix Rank41.Incidence
variable {n : ℕ} (r : Radial n)


open Pencil

theorem no_eigen_large (gr : r.Graph) (d : finrank ℂ r.H = 3)
    (large : 7 ≤ finrank ℂ r.pairSpace) {w : V} (nw : w ≠ 0)
    (hw : w ∈ r.H) (μ : ℂ) : (w,μ • w) ∉ r.E := by
  intro e
  let L := (colOuter w).comp (perp r.y).subtype
  have inj : Function.Injective L := by
    apply (injective_iff_map_eq_zero _).mpr
    intro z eq
    change vecMulVec z.val w = 0 at eq
    exact Subtype.ext ((vecMulVec_eq_zero.mp eq).resolve_right nw)
  have a : r.pairSpace ≤ rowsIn r.H ⊓ r.U := fun _ h => ⟨r.pair_to_H h,r.pair_le h⟩
  have b : LinearMap.range L ≤ rowsIn r.H ⊓ r.U := by
    rintro _ ⟨z,rfl⟩
    refine ⟨outer_rows _ hw,?_⟩
    change vecMul r.y (vecMulVec z.val w) = 0
    rw [vecMul_vecMulVec,show r.y ⬝ᵥ z.val = 0 from z.property,zero_smul]
  have dim := row_capacity r.H r.g.toFrame.right_ne
  rw [d] at dim
  obtain ⟨_,h,⟨z,rfl⟩,n⟩ := cross_nonzero a b (by
    rw [LinearMap.finrank_range_of_inj inj,perp_dim r.g.toFrame.right_ne]
    unfold U
    omega)
  exact r.no_eigen_pair gr e z.val h n

theorem extend_lift (gr : r.Graph) :
    ∃ Z : V →ₗ[ℂ] V, ∀ w ∈ r.H, (w,Z w) ∈ r.E := by
  obtain ⟨L,e⟩ := r.lift_exists gr
  obtain ⟨P,h⟩ := r.H.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr r.H.subtype_injective)
  refine ⟨L.comp P,fun w hw => ?_⟩
  have k : P w = (⟨w,hw⟩ : r.H) := LinearMap.congr_fun h (⟨w,hw⟩ : r.H)
  rw [LinearMap.comp_apply,k]
  exact e ⟨w,hw⟩

theorem grow (gr : r.Graph) (d : finrank ℂ r.H = 3)
    (large : 7 ≤ finrank ℂ r.pairSpace) {Z : V →ₗ[ℂ] V}
    (e : ∀ w ∈ r.H, (w,Z w) ∈ r.E)
    {A B : Submodule ℂ V} (s : A ≤ r.H) (ne : 1 ≤ finrank ℂ A)
    (l : A ≤ B) (t : A ≤ B.comap Z) : finrank ℂ A < finrank ℂ B := by
  apply Submodule.finrank_lt_finrank_of_lt
  apply lt_of_le_of_ne l
  intro f
  subst B
  have : Nontrivial A := finrank_pos_iff.mp (show 0 < finrank ℂ A from ne)
  let L := (Z.domRestrict A).codRestrict A (fun x => t x.property)
  obtain ⟨μ,q⟩ := Module.End.exists_eigenvalue L
  obtain ⟨x,hx⟩ := q.exists_hasEigenvector
  have eq : Z x.val = μ • x.val := congrArg Subtype.val hx.apply_eq_smul
  exact r.no_eigen_large gr d large (fun v => hx.2 (Subtype.ext v)) (s x.property) μ
    (by rw [← eq]; exact e _ (s x.property))

theorem chain_start (Z : V →ₗ[ℂ] V) (d : finrank ℂ r.H = 3) :
    ∃ a ∈ r.H, a ≠ (0 : V) ∧ Z a ∈ r.H ∧ Z (Z a) ∈ r.H := by
  let Q := r.H.mkQ
  let L := (Q.comp (Z.domRestrict r.H)).prod (Q.comp ((Z.comp Z).domRestrict r.H))
  have k := r.H.finrank_quotient_add_finrank
  rw [dimV] at k
  have nb : LinearMap.ker L ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by rw [finrank_prod]; omega)
  obtain ⟨x,hx,nx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot nb
  have p : L x = 0 := hx
  exact ⟨x.val,x.property,fun z => nx (Subtype.ext z),
    (Submodule.Quotient.mk_eq_zero _).mp (congrArg Prod.fst p),
    (Submodule.Quotient.mk_eq_zero _).mp (congrArg Prod.snd p)⟩

end Rank41.Radial

#print axioms Rank41.Radial.grow
#print axioms Rank41.Radial.chain_start
