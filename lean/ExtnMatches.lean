import ExtnWave

/-! # The number of matched equations with a single response -/

noncomputable section
namespace Rank41.Extn
open Module Matrix Rank41.Incidence Radial Motion Pencil Filter
variable {n : ℕ} (r : Radial n)

variable {r} {b : V}

def framePair (r : Radial n) (b : V) (U W : r.pairSpace) :=
  (r.shot b U).coprod (-(r.shot b W))

theorem free_shot (p : r.Normal b) {U W : r.pairSpace} (nu : U ≠ 0)
    (ne : W ∉ line U) : LinearPencil.Free (r.shot b U) (r.shot b W) := by
  have inj (A : r.pairSpace) (na : A ≠ 0) : Function.Injective (r.shot b A) :=
    (injective_iff_map_eq_zero _).mpr fun _ h =>
      r.faithful p (r.pair_le A.property) (fun e => na (Subtype.ext e)) h
  have nw : W ≠ 0 := by rintro rfl; exact ne (Submodule.zero_mem _)
  refine ⟨inj U nu,inj W nw,?_⟩
  intro t x e
  have h : W - t • U ≠ 0 :=
    fun z => ne (Submodule.mem_span_singleton.mpr ⟨_,(sub_eq_zero.mp z).symm⟩)
  apply inj _ h
  rw [map_zero,shot_apply,Submodule.coe_sub,Submodule.coe_smul,map_sub,map_smul]
  exact sub_eq_zero.mpr e

namespace Single

def Open (s : Single r) (b : V) := ∃ w ∈ r.simult, s.β b w ≠ 0

theorem open_some (s : Single r) (d : finrank ℂ r.simult = 14) :
    ∃ P : V → Prop, General P ∧ ∀ b, P b → s.Open b := by
  obtain ⟨w,hw,n⟩ := SetLike.exists_of_lt (lt_of_le_of_ne r.real_sub (by
    intro e
    rw [← e,r.dim_real] at d
    contradiction))
  have u : ¬ ∀ b, s.β b w = 0 := fun k => n (s.span w hw k)
  obtain ⟨b,h⟩ := not_forall.mp u
  let l := (LinearMap.applyₗ w).comp s.β
  have ne : LinearMap.ker l ≠ ⊤ := fun e => h (show b ∈ LinearMap.ker l by rw [e]; trivial)
  exact ⟨_,proper _ ne,fun _ k => ⟨w,hw,k⟩⟩

theorem full_target (s : Single r) (g : r.Covered) (p : r.Normal b) (a : s.Open b) :
    Function.Surjective (((s.σ b).prod (s.β b)).domRestrict r.simult) := by
  obtain ⟨w,hw,nw⟩ := a
  obtain ⟨z,yz,bz⟩ := p.1
  rintro ⟨v,t⟩
  let c := t / s.β b w
  let B := vecMulVec z ((b ⬝ᵥ z)⁻¹ • (v-c • s.σ b w))
  have yB : vecMul r.y B = 0 := by unfold B; rw [vecMul_vecMulVec,yz,zero_smul]
  have h : send r.F r.X B ∈ r.realWords := ⟨_,yB,rfl⟩
  refine ⟨⟨send r.F r.X B + c • w,r.simult.add_mem (r.real_sub h) (r.simult.smul_mem _ hw)⟩,
    Prod.ext ?_ ?_⟩
  · change s.σ b (send r.F r.X B + c • w) = v
    rw [map_add,map_smul,s.base g b yB]
    unfold B
    rw [vecMul_vecMulVec,smul_inv_smul₀ bz,sub_add_cancel]
  · change s.β b (send r.F r.X B + c • w) = t
    rw [map_add,map_smul,s.off _ _ h,zero_add,smul_eq_mul]
    exact div_mul_cancel₀ _ nw

def Quiet (s : Single r) (b : V) := ∀ B ∈ r.onPlane b, s.silent b B

theorem pair_rank (s : Single r) (g : r.Covered) (p : r.Normal b) (a : s.Open b)
    (d : finrank ℂ r.simult = 14) {U W : r.pairSpace}
    (hu : U ∈ r.onPlane b) (hw : W ∈ r.onPlane b) :
    2 ≤ finrank ℂ (LinearMap.ker (framePair r b U W)) ∧
    (s.Quiet b → 3 ≤ finrank ℂ (LinearMap.ker (framePair r b U W))) := by
  let L := framePair r b U W
  let R := LinearMap.range L
  have sub : R ≤ r.simult := by
    rintro _ ⟨⟨x,y⟩,rfl⟩
    exact r.simult.add_mem (r.shot_simult g hu ⟨x,rfl⟩)
      (r.simult.neg_mem (r.shot_simult g hw ⟨y,rfl⟩))
  let E := ((s.σ b).prod (s.β b)).domRestrict r.simult
  let K := (LinearMap.ker E).map r.simult.subtype
  have kd : finrank ℂ K = 9 := by
    unfold K
    rw [Submodule.finrank_map_subtype_eq]
    have u := E.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr (s.full_target g p a),finrank_top,
      finrank_prod,dimV,finrank_self,d] at u
    omega
  have eq (w : Words n) (h : w ∈ R) (z : s.β b w = 0) : w ∈ K := by
    refine ⟨⟨_,sub h⟩,LinearMap.mem_ker.mpr (Prod.ext ?_ z),rfl⟩
    change s.σ b w = 0
    obtain ⟨⟨x,y⟩,rfl⟩ := h
    change s.σ b (r.shot b U x + -r.shot b W y) = 0
    rw [map_add,map_neg,s.no_row g hu,s.no_row g hw,neg_zero,zero_add]
  let J := (s.β b).domRestrict R
  have l : (LinearMap.ker J).map R.subtype ≤ K := by
    rintro _ ⟨x,h,rfl⟩
    exact eq _ x.property h
  have small := Submodule.finrank_mono l
  rw [Submodule.finrank_map_subtype_eq,kd] at small
  have k := J.finrank_range_add_finrank_ker
  have u := Submodule.finrank_le (LinearMap.range J)
  rw [finrank_self] at u
  have t := L.finrank_range_add_finrank_ker
  rw [finrank_prod,dimT] at t
  change finrank ℂ R + _ = _ at t
  change 2 ≤ finrank ℂ (LinearMap.ker L) ∧ (s.Quiet b → 3 ≤ finrank ℂ (LinearMap.ker L))
  refine ⟨by omega,?_⟩
  intro q
  have w : R ≤ K := by
    intro w hw'
    apply eq _ hw'
    obtain ⟨⟨x,y⟩,rfl⟩ := hw'
    change s.β b (r.shot b U x + -r.shot b W y) = 0
    rw [map_add,map_neg,q U hu x,q W hw y,neg_zero,zero_add]
  have e := Submodule.finrank_mono w
  omega

theorem equations_rank (s : Single r) (g : r.Covered) (p : r.Normal b) (a : s.Open b)
    (f : s.Flows b) (d : finrank ℂ r.simult = 14) (l : 2 ≤ finrank ℂ (r.onPlane b)) :
    s.equations b ≠ ⊥ ∧ (s.Quiet b → 3 ≤ finrank ℂ (s.equations b)) := by
  obtain ⟨U,mU,nu,k⟩ := r.full_pattern _ (by omega : 1 ≤ finrank ℂ (r.onPlane b))
  obtain ⟨W,mW,ne⟩ : ∃ W ∈ r.onPlane b, W ∉ line U := by
    by_contra! bad
    have t := (Submodule.finrank_mono (show r.onPlane b ≤ line U from fun _ h => bad _ h)).trans
      (line_le _)
    omega
  let K := LinearMap.ker (framePair r b U W)
  let P := (LinearMap.fst ℂ T T).domRestrict K
  let Q := (LinearMap.snd ℂ T T).domRestrict K
  have mt (x : K) : r.shot b U (P x) = r.shot b W (Q x) :=
    sub_eq_zero.mp (by rw [sub_eq_add_neg]; exact x.property)
  have pen := free_shot p nu ne
  have ip : Function.Injective P := fun x y e => Subtype.ext
    (Prod.ext e (pen.right ((mt x).symm.trans ((congrArg (r.shot b U) e).trans (mt y)))))
  have nq (x : K) (nx : x ≠ 0) (c : ℂ) (e : Q x = c • P x) : False := by
    apply nx
    apply ip
    apply combination_inj r p nu ne c
    have eq := mt x
    rw [e,map_smul] at eq
    rw [map_zero,map_zero]
    exact sub_eq_zero.mpr eq
  have mem (x y : K) : bracket P Q x y ∈ s.equations b := s.bracket_mem g f k P Q mt x y
  obtain ⟨d2,d3⟩ := s.pair_rank g p a d mU mW
  refine ⟨?_,fun h => three_brackets P Q (d3 h) ip nq _ mem⟩
  have : Nontrivial K := finrank_pos_iff.mp (show 0 < finrank ℂ K from lt_of_lt_of_le (by decide) d2)
  obtain ⟨x,nx⟩ := exists_ne (0 : K)
  obtain ⟨y,ny⟩ := second (x := x) d2
  intro z
  have h := mem x y
  rw [z,Submodule.mem_bot] at h
  exact ny (bracket_ne P Q ip nq x nx y h)

end Single
end Rank41.Extn

#print axioms Rank41.Extn.Single.equations_rank
