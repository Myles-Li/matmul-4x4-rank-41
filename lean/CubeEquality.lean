import CubeCoordinates

/-! # Distinct full blocks cannot share their first image at equality -/

noncomputable section
namespace Rank41.Wide
open Module Matrix Rank41.Incidence

open CoefficientRankSum RectangularCompletion

open Triangular
variable {ι : Type} [Fintype ι] (F : Square ℂ ι)


open scoped Classical in
theorem front_basis (h : Correct F) (small : ∑ i, (first F i).rank ≤ 64)
    {i : ι} {w : V} (hw : w ∈ cols (first F i)) (j : ι) :
    (first F j) *ᵥ second F i *ᵥ (F.output j).transpose *ᵥ w =
      (if j = i then w else (0 : V)) := by
  classical
  let p : Pool F := fun k => if e : k = i then ⟨w,by rw [e]; exact hw⟩ else 0
  obtain ⟨X,he⟩ := encode_onto F h small p
  have z : X = blade w (second F i) := by
    apply LinearMap.ext
    intro u
    rw [readback F h X u,he,Finset.sum_eq_single i,blade_apply]
    · simp [p]
    · intro b _ n
      simp [p,n]
    · simp
  have t : front F j X = (p j).val := congrArg Subtype.val (congrFun he j)
  rw [z,blade_front] at t
  rw [t]
  by_cases n : j = i
  · subst j; simp [p]
  · simp [p,n]

theorem same_impossible (h : Correct F) (small : ∑ i, (first F i).rank ≤ 64)
    {i j : ι} (ne : j ≠ i) (ri : (first F i).rank = 3)
    (e : cols (first F j) = cols (first F i)) : False := by
  classical
  let D := cols (first F i)
  let W := fun k => (F.output k).transpose.mulVecLin.domRestrict D
  let B := (second F i).mulVecLin
  let R := B.comp (W j)
  have dim : finrank ℂ D = 3 := ri
  have self (k : ι) (u : cols (first F k)) :
      first F k *ᵥ second F k *ᵥ (F.output k).transpose *ᵥ u.val = u.val := by
    simpa using front_basis F h small u.property k
  have inj : Function.Injective (W j) := by
    intro a b eq
    have ja : a.val ∈ cols (first F j) := e.symm ▸ a.property
    have jb : b.val ∈ cols (first F j) := e.symm ▸ b.property
    apply Subtype.ext
    rw [← self _ ⟨_,ja⟩,← self _ ⟨_,jb⟩]
    exact congrArg (fun v => first F j *ᵥ second F j *ᵥ v) eq
  have bi : Function.Injective (B.comp (W i)) := by
    intro a b eq
    apply Subtype.ext
    exact (self i a).symm.trans ((congrArg (fun v => first F i *ᵥ v) eq).trans (self i b))
  have b : 3 ≤ (second F i).rank := by
    have le : LinearMap.range (B.comp (W i)) ≤ LinearMap.range B := LinearMap.range_comp_le_range _ _
    have v := Submodule.finrank_mono le
    rwa [LinearMap.finrank_range_of_inj bi,dim] at v
  have k : LinearMap.range R ≤ LinearMap.ker (first F j).mulVecLin := by
    rintro _ ⟨u,rfl⟩
    exact (front_basis F h small u.property j).trans (if_neg ne)
  have q : LinearMap.range ((W j).domRestrict (LinearMap.ker R)) ≤ LinearMap.ker B := by
    rintro _ ⟨u,rfl⟩
    exact u.property
  have m := Submodule.finrank_mono q
  rw [LinearMap.finrank_range_of_inj (show Function.Injective ((W j).domRestrict (LinearMap.ker R))
    from fun _ _ h => Subtype.ext (inj h))] at m
  have v := Submodule.finrank_mono k
  have l := R.finrank_range_add_finrank_ker
  have u := ker_dim (second F i)
  have t := ker_dim (first F j)
  have jj : (first F j).rank = 3 := (congrArg (fun S : Submodule ℂ V => finrank ℂ S) e).trans ri
  rw [dim] at l
  unfold B at m
  omega

end Rank41.Wide

#print axioms Rank41.Wide.same_impossible
