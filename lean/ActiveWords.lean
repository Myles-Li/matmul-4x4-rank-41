import MatrixEntries
import FourZeros
import RowRelations

/-! # A bound on all inactive positions -/

noncomputable section
namespace Rank41
open Module Matrix Rank41.Incidence

open CoefficientRankSum RectangularCompletion


variable {ι : Type} [Fintype ι]

def coordinateMap (s : Finset ι) : Word ℂ ι →ₗ[ℂ] (↥s → ℂ) :=
  LinearMap.pi fun k : ↥s => LinearMap.proj k.val

abbrev supportedOff (s : Finset ι) := LinearMap.ker (coordinateMap s)

omit [Fintype ι] in
theorem off_iff (s : Finset ι) (w : Word ℂ ι) :
    w ∈ supportedOff s ↔ ∀ i ∈ s, w i = 0 :=
  ⟨fun h i hi => congrFun (show coordinateMap s w = 0 from h) ⟨i,hi⟩,
    fun h => LinearMap.mem_ker.mpr (funext fun k => h k k.property)⟩

theorem dim_off (s : Finset ι) : s.card + finrank ℂ (supportedOff s) = Fintype.card ι := by
  classical
  have su : Function.Surjective (coordinateMap s) := by
    intro w
    refine ⟨fun i => if h : i ∈ s then w ⟨i,h⟩ else 0,?_⟩
    funext k
    change (if h : k.val ∈ s then w ⟨k.val,h⟩ else 0) = w k
    simp [k.property]
  have d := (coordinateMap s).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr su,finrank_top,finrank_pi,Fintype.card_coe,finrank_pi] at d
  exact d

theorem off_bound (F : Square ℂ ι) (s : Finset ι) :
    s.card + finrank ℂ (LinearMap.range ((out F).domRestrict (supportedOff s))) +
      finrank ℂ (outKer F s) = Fintype.card ι := by
  let f := (out F).domRestrict (supportedOff s)
  have eq : (LinearMap.ker f).map (supportedOff s).subtype = outKer F s := by
    ext w
    rw [outKer_mem]
    constructor
    · rintro ⟨a,ha,rfl⟩
      exact ⟨ha,(off_iff s _).mp a.property⟩
    · rintro ⟨h,z⟩
      exact ⟨⟨w,(off_iff _ _).mpr z⟩,h,rfl⟩
  rw [← eq,Submodule.finrank_map_subtype_eq,add_assoc,f.finrank_range_add_finrank_ker,dim_off]

variable {F : Square ℂ ι} {i j : ι} {x y d e c : V} {s : Finset ι}

theorem at_least_seventeen (h : Correct F) (g : GeneralPoint F i j x y d e c)
    (sil : Silent F (vecMulVec x y) s) : 17 ≤ finrank ℂ (outKer F s) := by
  let X := vecMulVec x y
  let P := (send F X).comp (RowsOff y).subtype
  have hp (B : RowsOff y) : P B ∈ outKer F s := by
    rw [outKer_mem]
    change out F (send F X B) = 0 ∧ _
    have v : vecMul y B.val = 0 := B.property
    rw [recover F h,vecMulVec_mul,v,vecMulVec_zero]
    exact ⟨rfl, fun k hk => by simp [P,X,sil k hk]⟩
  let L := P.codRestrict (outKer F s) hp
  have linj : Function.Injective L := fun _ _ eq =>
    Subtype.ext (weighted_injective F h g.toFrame.left_ne g.detects (congrArg Subtype.val eq))
  have le : LinearMap.range L ≤ LinearMap.ker (gapMap F X s) := by
    rintro _ ⟨B,rfl⟩
    rw [LinearMap.mem_ker,gapMap,LinearMap.comp_apply,Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    exact ⟨B.val,rfl⟩
  have q := Submodule.finrank_mono le
  rw [LinearMap.finrank_range_of_inj linj, rowsOff_dim g.toFrame.right_ne] at q
  have z := (gapMap F X s).finrank_range_add_finrank_ker
  have a : 5 ≤ finrank ℂ (LinearMap.range (gapMap F X s)) := gap_ge_five h g sil
  omega

theorem active_twelve (h : Correct F) (g : GeneralPoint F i j x y d e c)
    (sil : Silent F (vecMulVec x y) s) :
    12 ≤ finrank ℂ (LinearMap.range ((out F).domRestrict (supportedOff s))) := by
  obtain ⟨p,q,P⟩ := Pure.choose g.toFrame
  obtain ⟨v,yv⟩ := normalized_dot g.toFrame.right_ne
  let U := LinearMap.range ((out F).domRestrict (supportedOff s))
  let X := vecMulVec x y
  have mem (M : Mat4) (hm : Respects F X M) (B : Mat4) : M * B ∈ U := by
    have off := (off_iff s (send F M B)).mpr (fun k hk => by
      rw [send_apply,hm k (sil k hk),zero_mul])
    exact ⟨⟨_,off⟩,recover _ h _ _⟩
  have inner (a : V) (ha : Respects F X (vecMulVec a y)) (w : V) : vecMulVec a w ∈ U := by
    have t := mem _ ha (vecMulVec v w)
    rwa [vecMulVec_mul,vecMul_vecMulVec,yv,one_smul] at t
  have mx := inner x (fun _ h => h)
  have mp := inner p (g.pure_respects P)
  let a := lift (F.left i) (F.left j) x d e c
  have ha := lift_eq g.toFrame c
  have ma (w : V) : vecMulVec a w ∈ U := by
    have t := mem (tangent x y a c) (g.inactive a c ha.1 ha.2) (vecMulVec v w)
    rw [tangent,Matrix.add_mul,vecMulVec_mul,vecMulVec_mul,vecMul_vecMulVec,yv,one_smul] at t
    exact (Submodule.add_mem_iff_left U (mx _)).mp t
  have na : F.left i (vecMulVec a y) ≠ 0 := by
    intro z
    have e := ha.1
    rw [tangent,map_add,show F.left i (vecMulVec a y) = 0 from z,zero_add] at e
    exact g.step e
  let L := (rowOuter a).coprod ((rowOuter p).coprod (rowOuter x))
  have inj : Function.Injective L := by
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨l,t,w⟩ eq
    change vecMulVec a l + (vecMulVec p t + vecMulVec x w) = 0 at eq
    have u := congrArg (Radial.probe (evalCol (F.left i) y)) eq
    simp only [map_add,map_zero,Radial.probe_outer,evalCol_apply,P.ap,g.ax,zero_smul,add_zero] at u
    obtain rfl := (smul_eq_zero.mp u).resolve_left na
    rw [vecMulVec_zero,zero_add] at eq
    have z := congrArg (Radial.probe q) eq
    rw [map_add,map_zero,Radial.probe_outer,Radial.probe_outer,P.qx,zero_smul,add_zero] at z
    obtain rfl := (smul_eq_zero.mp z).resolve_left P.qp
    rw [vecMulVec_zero,zero_add,vecMulVec_eq_zero] at eq
    obtain rfl := eq.resolve_left g.toFrame.left_ne
    rfl
  have sub : LinearMap.range L ≤ U := by
    rintro _ ⟨⟨l,t,w⟩,rfl⟩
    exact U.add_mem (ma l) (U.add_mem (mp t) (mx w))
  have m := Submodule.finrank_mono sub
  rw [LinearMap.finrank_range_of_inj inj,finrank_prod,finrank_prod,
    show finrank ℂ V = 4 by simp [V,V4]] at m
  exact m

theorem silent_limit (h : Correct F) (g : GeneralPoint F i j x y d e c)
    (sil : Silent F (vecMulVec x y) s) : 29 + s.card ≤ Fintype.card ι := by
  have a := active_twelve h g sil
  have b := at_least_seventeen h g sil
  have c := off_bound F s
  omega

end Rank41

#print axioms Rank41.silent_limit
