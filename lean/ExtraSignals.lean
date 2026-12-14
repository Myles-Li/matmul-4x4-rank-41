import ExtraShelf

/-! # At most four independent first readings on the exceptional support -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter

open Poles
variable {r : Radial 40} {s : Split r} {b : V} {B : r.pairSpace} {J : Finset (Fin 40)}


namespace Split
variable (s)

def signals : Mat4 →ₗ[ℂ] Words 40 where
  toFun M := r.scale (r.adjust M) s.k
  map_add' M N := by
    funext i
    simp only [map_add,scale_apply,Pi.add_apply,add_div,add_mul]
  map_smul' t M := by
    funext i
    simp only [map_smul,scale_apply,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    ring

theorem output_three (h : s.Ready) : rk ((out r.F).comp s.signals) ≤ 3 := by
  let U := LinearMap.range s.K
  let _ := Module.addCommMonoidToAddCommGroup ℂ (M := U)
  let e := Module.finBasis ℂ U
  have low : finrank ℂ U ≤ 3 := by
    have l := Submodule.finrank_mono ((Submodule.span_singleton_le_iff_mem _ _).mpr
      (show r.y ∈ LinearMap.ker s.K from s.base))
    rw [finrank_span_singleton r.g.toFrame.right_ne] at l
    have m := s.K.finrank_range_add_finrank_ker
    rw [dimV] at m
    unfold U
    omega
  have sm (u : U) : Small u.val := by
    obtain ⟨a,m⟩ := u.property
    exact m ▸ h a
  choose f C k using fun i => sm (e i)
  let W := Submodule.span ℂ (Set.range C)
  have d : finrank ℂ W ≤ 3 := by
    have p := finrank_span_le_card (R := ℂ) (Set.range C)
    rw [Set.toFinset_card] at p
    exact p.trans ((Fintype.card_range_le C).trans (by rw [Fintype.card_fin]; exact low))
  have sub : LinearMap.range ((out r.F).comp s.signals) ≤ W := by
    rintro _ ⟨M,rfl⟩
    rw [sum_columns M,map_sum]
    apply Submodule.sum_mem
    intro i _
    let u := s.K.rangeRestrict (Pi.single i 1)
    let a := M *ᵥ Pi.single i 1
    change u.val a ∈ W
    let L := (LinearMap.applyₗ a).comp U.subtype
    change L u ∈ W
    rw [← e.sum_repr u,map_sum]
    apply Submodule.sum_mem
    intro j _
    rw [map_smul]
    apply W.smul_mem
    change (e j).val a ∈ W
    rw [k]
    exact W.smul_mem _ (Submodule.subset_span (Set.mem_range_self j))
  exact (Submodule.finrank_mono sub).trans d

theorem four (h : s.Ready) (c : s.Circuit) : rk s.signals ≤ 4 := by
  let U := LinearMap.range s.signals
  have l : U ⊓ LinearMap.ker (out r.F) ≤ line s.k := by
    rintro w ⟨⟨M,rfl⟩,z⟩
    exact c.unique (s.scaled _) z
  have a := (Submodule.finrank_mono l).trans (line_le s.k)
  have b := Twv.balance U (out r.F)
  have k : finrank ℂ (U.map (out r.F)) ≤ 3 := by
    unfold U
    rw [← LinearMap.range_comp]
    exact s.output_three h
  exact b.ge.trans (Nat.add_le_add k a)

end Split

end Rank41.Extra

#print axioms Rank41.Extra.Split.output_three
#print axioms Rank41.Extra.Split.four
