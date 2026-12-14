import CrossLaw

/-! # A dimension loss for multipliers with a physical lift -/

noncomputable section
namespace Rank41.Radial
open Module Matrix Rank41.Incidence
variable {n : ℕ} (r : Radial n)

open Motion


open Pencil

def lateral (b : V) := (atRow b).comp r.splitWord
abbrev thin (b : V) := r.realWords ⊓ LinearMap.ker (r.lateral b)

theorem dim_thin {b : V} (good : ∃ z, r.y ⬝ᵥ z = 0 ∧ b ⬝ᵥ z ≠ 0) :
    finrank ℂ (r.thin b) = 8 := by
  let L := (r.lateral b).domRestrict r.realWords
  obtain ⟨z,hy,hb⟩ := good
  have su : Function.Surjective L := by
    intro u
    let B := vecMulVec z ((b ⬝ᵥ z)⁻¹ • u)
    have h : vecMul r.y B = 0 := by rw [show B = _ from rfl,vecMul_vecMulVec,hy,zero_smul]
    refine ⟨⟨send r.F r.X B,⟨_,h,rfl⟩⟩,?_⟩
    change vecMul b (r.splitWord (send r.F r.X B)) = u
    rw [splitWord_eq,show B = _ from rfl,vecMul_vecMulVec,smul_inv_smul₀ hb]
  have eq : (LinearMap.ker L).map r.realWords.subtype = r.thin b := by
    ext w
    constructor
    · rintro ⟨u,e,rfl⟩; exact ⟨u.property,e⟩
    · rintro ⟨m,h⟩; exact ⟨⟨_,m⟩,h,rfl⟩
  have q := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr su,finrank_top,dimV,dim_real] at q
  rw [← eq,Submodule.finrank_map_subtype_eq]
  omega

theorem small_tail (K : Submodule ℂ T) {a : V} (h : ∀ u ∈ K, u.1 ∈ ray a) :
    finrank ℂ K ≤ 3 := by
  let L := (head.domRestrict K).codRestrict (ray a) (fun u => h _ u.property)
  have inj : Function.Injective (L.prod (tail.domRestrict K)) :=
    fun _ _ e => Subtype.ext
      (Prod.ext (congrArg Subtype.val (congrArg Prod.fst e)) (congrArg (fun z : ray a × ℂ × ℂ => z.2) e))
  have d := LinearMap.finrank_le_finrank_of_injective inj
  rw [finrank_prod,finrank_prod,finrank_self] at d
  have q := dim_ray a
  omega

theorem column_ray {a b u v : V} (e : vecMulVec a u = vecMulVec b v) (n : u ≠ 0) :
    a ∈ ray b := by
  obtain ⟨z,hz⟩ := normalized_dot n
  have k := congrArg (atCol z) e
  rw [atCol_apply,atCol_apply,outer_apply,outer_apply,hz,one_smul] at k
  exact Submodule.mem_span_singleton.mpr ⟨_,k.symm⟩

def goodShots (b : V) := ∀ B : r.pairSpace, B ∈ r.onPlane b → B ≠ 0 →
    Function.Injective (r.shot b B)

theorem wide_real (g : r.Covered) (small : finrank ℂ r.simult ≤ 14)
    {b : V} {W : r.pairSpace} (hw : W ∈ r.onPlane b) (inj : Function.Injective (r.shot b W)) :
    4 ≤ finrank ℂ (r.realWords.comap (r.shot b W)) := by
  let L := r.shot b W
  have s := Submodule.finrank_mono (sup_le (r.shot_simult g hw) r.real_sub)
  have c := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range L) r.realWords
  rw [LinearMap.finrank_range_of_inj inj,dimT,dim_real] at c
  have eq : (r.realWords.comap L).map L = LinearMap.range L ⊓ r.realWords := by
    ext w
    constructor
    · rintro ⟨u,hu,rfl⟩; exact ⟨⟨u,rfl⟩,hu⟩
    · rintro ⟨⟨u,rfl⟩,hu⟩; exact ⟨_,hu,rfl⟩
  have q := Submodule.finrank_map_le L (r.realWords.comap L)
  rw [eq] at q
  unfold L at q c
  omega


theorem shot_thin (g : r.Covered) (small : finrank ℂ r.simult ≤ 14)
    {b : V} {W : r.pairSpace} (hw : W ∈ r.onPlane b) (inj : Function.Injective (r.shot b W))
    (u : T) (m : r.shot b W u ∈ r.realWords) : r.shot b W u ∈ r.thin b := by
  refine ⟨m,?_⟩
  let H := r.physical b W
  change vecMul b (H u) = 0
  by_contra n
  have low := r.wide_real g small hw inj
  apply Nat.not_le_of_lt low
  apply small_tail _ (a := u.1)
  intro v hv
  have t (x y : T) (m : r.shot b W x ∈ r.realWords) :
      r.decode (r.panel b y) (r.shot b W x) = vecMulVec y.1 (vecMul b (H x)) := by
    have q := r.split_real m
    rw [← q.2,decode_x _ _ (r.panel_off g _ _),panel_mul _ _ _ _ q.1]
    rfl
  apply column_ray (v := vecMul b (H v)) _ n
  rw [← t u v m,← t v u hv,shot_apply,shot_apply,decode_exchange]

theorem shot_bound (g : r.Covered) (small : finrank ℂ r.simult ≤ 14) {b : V}
    (good : ∃ z, r.y ⬝ᵥ z = 0 ∧ b ⬝ᵥ z ≠ 0)
    {B W : r.pairSpace} (hb : B ∈ r.onPlane b) (hw : W ∈ r.onPlane b)
    (inj : Function.Injective (r.shot b W)) (ip : Function.Injective (r.shot b B))
    (p : r.family b B = 0) :
    finrank ℂ (LinearMap.range (r.shot b B) ⊔ LinearMap.range (r.shot b W) :
      Submodule ℂ (Words n)) ≤ 10 := by
  let D := LinearMap.range (r.shot b B) ⊔ LinearMap.range (r.shot b W)
  have sub : D ⊓ r.realWords ≤ r.thin b := by
    rintro w ⟨hd,hr⟩
    obtain ⟨_,⟨u,rfl⟩,_,⟨v,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hd
    have m : r.shot b B u ∈ r.realWords :=
      ⟨_,(physical_at p u).1,(physical_at p u).2⟩
    have t := (r.realWords.add_mem_iff_right m).mp hr
    exact (r.thin b).add_mem (r.shot_thin g small hb ip u m) (r.shot_thin g small hw inj v t)
  have s : D ⊔ r.realWords ≤ r.simult :=
    sup_le (sup_le (r.shot_simult g hb) (r.shot_simult g hw)) r.real_sub
  have a := (Submodule.finrank_mono s).trans small
  have c := (Submodule.finrank_mono sub).trans (r.dim_thin good).le
  have d := Submodule.finrank_sup_add_finrank_inf_eq D r.realWords
  rw [r.dim_real] at d
  change finrank ℂ D ≤ 10
  omega

end Rank41.Radial

#print axioms Rank41.Radial.wide_real
#print axioms Rank41.Radial.dim_thin
