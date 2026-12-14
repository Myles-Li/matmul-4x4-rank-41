import PowerGrowth

/-! # The shift chain fills the quotient -/

noncomputable section
namespace Rank41.Radial
open Module Matrix Rank41.Incidence
variable {n : ℕ} (r : Radial n)


open Pencil

theorem four_gained (g : r.Strong) (gr : r.Graph) (d : finrank ℂ r.H = 3)
    (large : 7 ≤ finrank ℂ r.pairSpace) :
    ∃ a v : V, (a,v) ∈ r.E ∧ r.gained a = ⊤ := by
  obtain ⟨Z,e⟩ := r.extend_lift gr
  obtain ⟨a,ma,na,mv,mu⟩ := r.chain_start Z d
  let v := Z a
  let u := Z v
  let w := Z u
  have ev := e _ ma
  have eu := e _ mv
  have ew := e _ mu
  obtain ⟨_,c1,c2,c3⟩ := r.advance_carry g.cov ev eu ew
  let K := r.gained a
  have ga := r.gain_base g.cov a
  have gv := r.gain_next g ev ga c1
  have gu := r.gain_next g eu gv c2
  have gw := r.gain_next g ew gu c3
  have sub {b : V} {A : Submodule ℂ V} (m : b ∈ A) : ray b ≤ A :=
    (Submodule.span_singleton_le_iff_mem _ _).mpr m
  have mv' : v ∈ ray v := Submodule.mem_span_singleton_self _
  have mu' : u ∈ ray u := Submodule.mem_span_singleton_self _
  let R := ray a ⊔ ray v
  let S := R ⊔ ray u
  have x : finrank ℂ (ray a) = 1 := finrank_span_singleton na
  have y : finrank ℂ (ray a) < finrank ℂ R :=
    r.grow gr d large e (sub ma) x.ge le_sup_left (sub (Submodule.mem_sup_right mv'))
  have z : finrank ℂ R < finrank ℂ S :=
    r.grow gr d large e (sup_le (sub ma) (sub mv)) (by omega) le_sup_left
      (sup_le (sub (Submodule.mem_sup_left (Submodule.mem_sup_right mv')))
        (sub (Submodule.mem_sup_right mu')))
  have k : finrank ℂ S < finrank ℂ K :=
    r.grow gr d large e (sup_le (sup_le (sub ma) (sub mv)) (sub mu)) (by omega)
      (sup_le (sup_le (sub ga) (sub gv)) (sub gu))
      (sup_le (sup_le (sub gv) (sub gu)) (sub gw))
  refine ⟨a,v,ev,Submodule.eq_top_of_finrank_eq ?_⟩
  exact le_antisymm K.finrank_le (show finrank ℂ V ≤ finrank ℂ K by rw [dimV]; omega)

theorem bundle_onto {a : V} (h : r.gained a = ⊤) : Function.Surjective (r.bundle a) := by
  intro x
  obtain ⟨p,hp⟩ := r.errors.mkQ.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr r.errors.mkQ_surjective)
  let L := p.comp x
  let M := fun i : Fin 4 => ((atCol (Pi.single i 1)).comp L).toMatrix'
  have split (z : V) : ∑ i, vecMulVec (M i *ᵥ z) (Pi.single i 1 : V) = L z := by
    ext i j
    rw [Matrix.sum_apply,Finset.sum_eq_single j]
    · simp [M,LinearMap.toMatrix'_mulVec,vecMulVec_apply]
    · intro b _ nb
      simp [vecMulVec_apply,Pi.single_eq_of_ne (Ne.symm nb)]
    · simp
  have eq : (∑ i, r.splice (Pi.single i 1) (M i)) = x := by
    apply LinearMap.ext
    intro z
    simp only [LinearMap.sum_apply,splice_apply,← map_sum,split]
    exact LinearMap.congr_fun hp (x z)
  have s : x ∈ LinearMap.range (r.bundle a) := by
    rw [← eq]
    apply Submodule.sum_mem
    intro i _
    have g : (Pi.single i 1 : V) ∈ r.gained a := by rw [h]; trivial
    exact g (M i)
  exact s

theorem compact_source (g : r.Covered)
    (s : n ≤ 38 + r.I.card) (e : 3 ≤ finrank ℂ r.E) (j : finrank ℂ r.J ≤ 4) :
    finrank ℂ r.Source ≤ finrank ℂ r.Channel := by
  have m : r.I.card + finrank ℂ r.activeSpace = n := by
    simpa only [Fintype.card_fin] using dim_off r.I
  have a := r.err_dim g
  have t := r.errors.finrank_quotient_add_finrank
  rw [dimM] at t
  have l : finrank ℂ (Mat4 ⧸ r.errors) + finrank ℂ r.errors = 16 := t
  unfold Source Channel
  rw [finrank_linearMap,finrank_prod,finrank_prod,finrank_self,dimV]
  omega

theorem bundle_inj (g : r.Covered)
    (s : n ≤ 38 + r.I.card) (e : 3 ≤ finrank ℂ r.E) (j : finrank ℂ r.J ≤ 4)
    {a : V} (h : r.gained a = ⊤) : Function.Injective (r.bundle a) := by
  have eq := le_antisymm (r.compact_source g s e j)
    (LinearMap.finrank_le_finrank_of_surjective (r.bundle_onto h))
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank eq).mpr (r.bundle_onto h)

end Rank41.Radial

#print axioms Rank41.Radial.four_gained
#print axioms Rank41.Radial.bundle_onto
