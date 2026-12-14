import ExtnDisplacement

/-! # First-order motion at a finite list of subspaces -/

noncomputable section
namespace Rank41.Extn
open Module Matrix Rank41.Incidence Radial Motion Pencil Filter
variable {n : ℕ} (r : Radial n)

def Travels (b : V) (W : Submodule ℂ (Words n)) : Prop :=
  ∀ B : r.pairSpace, LinearMap.range (r.shot b B) ≤ W → ∀ c, ∃ C : r.pairSpace,
    (∀ i, r.F.right i B.val = 0 → r.F.right i C.val = 0) ∧
    ∀ x, variation r b c B C x ∈ W

theorem travels_general {P : V → Prop} (p : General P)
    (W : Submodule ℂ (Words n)) (s : r.realWords ≤ W) :
    ∃ H : V → Prop, General H ∧ ∀ b, H b → P b ∧ Travels r b W := by
  let L := (LinearMap.compRight ℂ (LinearMap.compRight (M := T) ℂ W.mkQ)).comp (samples r)
  obtain ⟨H,h,k⟩ := Single.selected (r := r) p L LinearMap.id
  refine ⟨H,h,fun b hb => ⟨(k b hb).1,?_⟩⟩
  intro B m c
  have e : L b B = 0 := by
    apply LinearMap.ext
    intro x
    have d : samples r b B x ∈ W := by
      have t := W.sub_mem (m ⟨x,rfl⟩) (s (samples_real r b B x))
      rwa [sub_sub_cancel] at t
    exact (Submodule.Quotient.mk_eq_zero _).mpr d
  obtain ⟨C,hC,z⟩ := (k b hb).2 B e c
  refine ⟨C,hC,?_⟩
  intro x
  have t : samples r b C x + samples r c B x ∈ W := by
    apply (Submodule.Quotient.mk_eq_zero _).mp
    change W.mkQ (_+_) = 0
    rw [map_add]
    exact LinearMap.congr_fun z x
  have q := W.add_mem (s (samples_real r b C x)) t
  rw [← add_assoc,sub_add_cancel] at q
  exact q

theorem enrich_many {ι : Type} [Finite ι] {P : V → Prop} (p : General P)
    (D : ι → V → Prop)
    (step : ∀ i, ∀ W, General W → ∃ H, General H ∧ ∀ b, H b → W b ∧ D i b) :
    ∃ H, General H ∧ ∀ b, H b → P b ∧ ∀ i, D i b := by
  classical
  letI := Fintype.ofFinite ι
  suffices h : ∀ s : Finset ι, ∃ H, General H ∧ ∀ b, H b → P b ∧ ∀ i ∈ s, D i b by
    simpa using h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨P,p,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨W,h,k⟩ := ih
    obtain ⟨H,p,q⟩ := step i W h
    refine ⟨H,p,fun b hb => ⟨(k b (q b hb).1).1,?_⟩⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|m
    · exact (q b hb).2
    exact (k b (q b hb).1).2 j m

variable {r} {b : V} {B W : r.pairSpace}

theorem Good.other (a : Good r b) (m : B ∈ r.onPlane b) :
    ∃ W ∈ r.onPlane b, heat r b W ∉ line (heat r b B) := by
  obtain ⟨W,nw⟩ := second (x := (⟨B,m⟩ : r.onPlane b)) a.two
  refine ⟨_,W.property,?_⟩
  intro z
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp z
  have h : W.val - c • B ≠ 0 := fun e => nw
    (Submodule.mem_span_singleton.mpr ⟨c,Subtype.ext (sub_eq_zero.mp e).symm⟩)
  exact a.ne ((r.onPlane b).sub_mem W.property ((r.onPlane b).smul_mem c m)) h
    (by rw [map_sub,map_smul,hc,sub_self])

theorem Good.allows (a : Good r b) (t : Travels r b r.simult)
    (m : B ∈ r.onPlane b) (w : W ∈ r.onPlane b)
    (n : heat r b W ∉ line (heat r b B)) {s : SquareOf (heat r b B)}
    (k : Companion s (heat r b W)) : Allows r b B s k.p := by
  obtain ⟨z,dec⟩ := k.room (a.plays m) (a.plays w) n
  intro c
  obtain ⟨C,hC,v⟩ := t _ (r.shot_simult a.cov m) c
  let J := (energy r b).comp (variation r b c B C)
  have sub : LinearMap.range J ≤ a.room.K := by
    rintro _ ⟨x,rfl⟩
    exact ⟨_,v x,rfl⟩
  obtain ⟨v',f,g,e⟩ := dec J sub
  refine ⟨_,hC,v',f,g,heat r b W z,?_,e⟩
  intro x hx
  rw [heat_swap,k.eq,joint_left hx,joint_right hx,zero_smul,zero_smul,add_zero]
  rfl

end Rank41.Extn

#print axioms Rank41.Extn.Good.allows
