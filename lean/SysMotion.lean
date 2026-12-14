import ElevenInputs
import BinaryMap

/-! # A tangent with nonconstant row costs two extra terms -/

noncomputable section
namespace Rank41.Restriction
open Module Matrix Rank41.Incidence
open CoefficientRankSum RectangularCompletion Pencil
open scoped Classical

variable {ι κ : Type} [Fintype ι] [Fintype κ]
    {F : Square ℂ ι} {G : Square ℂ κ} {D H : Submodule ℂ V}
    {T : Submodule ℂ Mat4} {x y z w a b : V}


theorem narrow_motion (p : Point G D T x y) (c : CorrectOn G T)
    (m : MotionAt G T x y z a) (l : MotionAt G T x y w b)
    (na : a ∉ ray y) (M : Mat4) (mx : M *ᵥ x = 0) (mz : M *ᵥ z = 0)
    (h : reduced G x y (pack G (vecMulVec z y - vecMulVec x a) M) = 0)
    (g : reduced G x y (pack G (vecMulVec w y - vecMulVec x b) M) = 0) :
    M *ᵥ w = 0 := by
  obtain ⟨U,hu,eu⟩ := p.clear c h (motion_eval c m M mx)
  obtain ⟨W,hw,ew⟩ := p.clear c g (motion_eval c l M mx)
  have hit : send G W (vecMulVec z y - vecMulVec x a) =
      send G U (vecMulVec w y - vecMulVec x b) := by
    funext i
    by_cases k : G.right i (vecMulVec x y) = 0
    · simp [m.2 i k,l.2 i k]
    apply mul_left_cancel₀ k
    have u := congrFun hu i
    have v := congrFun hw i
    simp only [Xword,pack,send_apply,LinearMap.coe_mk,AddHom.coe_mk] at u v ⊢
    linear_combination G.right i (vecMulVec z y - vecMulVec x a) * v -
      G.right i (vecMulVec w y - vecMulVec x b) * u
  have t : W * (vecMulVec z y - vecMulVec x a) = U * (vecMulVec w y - vecMulVec x b) :=
    (c _ m.1 W).symm.trans ((congrArg (out G) hit).trans (c _ l.1 U))
  rw [Matrix.mul_sub,Matrix.mul_sub,mul_vecMulVec,mul_vecMulVec,
    mul_vecMulVec,mul_vecMulVec,eu,ew,mz,zero_vecMulVec,sub_zero] at t
  obtain ⟨_,v,tv⟩ := tests p.ny na
  have eq := congrArg (fun A => A *ᵥ v) t
  rw [sub_mulVec,outer_apply,outer_apply,outer_apply,dotProduct_comm y,
    dotProduct_comm a,tv.ae,tv.ne,zero_smul,one_smul,zero_sub,zero_smul,neg_eq_zero] at eq
  exact eq

theorem one_fixed (p : Point G D T x y) (c : CorrectOn G T) (d : finrank ℂ D = 3)
    (size : rk (obstacle G x y) ≤ 1)
    (z : V) (hz : z ∈ D) : vecMulVec z y ∈ T := by
  by_contra bad
  obtain ⟨w,hw,nw⟩ : ∃ w ∈ D, w ∉ ray x ⊔ ray z := by
    by_contra! h
    have a := (Submodule.finrank_mono (show D ≤ ray x ⊔ ray z from fun i m => h i m)).trans
      (dim_plane x z)
    omega
  obtain ⟨a,m⟩ := p.lift z hz
  obtain ⟨b,l⟩ := p.lift w hw
  have n : a ∉ fiber T x := fun v => bad ((T.sub_mem_iff_left v).mp m.1)
  have na : a ∉ ray y := fun h => n (((Submodule.span_singleton_le_iff_mem _ _).mpr p.row) h)
  let A := movement G x y z a
  let B := movement G x y w b
  let R := A.prod B
  let S := (atCol z).domRestrict (LinearMap.ker (atCol x))
  let U := (LinearMap.ker (R.prod S)).map (LinearMap.ker (atCol x)).subtype
  have ub : finrank ℂ U ≤ 4 := by
    have nz : z ∉ ray x := by
      intro h
      obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp h
      exact bad (by rw [smul_vecMulVec]; exact T.smul_mem _ p.row)
    apply three_zeros _ p.nx nz nw
    rintro _ ⟨M,hM,rfl⟩
    have v : R.prod S M = 0 := hM
    have u : R M = 0 := congrArg Prod.fst v
    have e : M.val *ᵥ z = 0 := congrArg Prod.snd v
    exact ⟨M.property,e,narrow_motion p c m l na _ M.property e
      (congrArg Prod.fst u) (congrArg Prod.snd u)⟩
  unfold U at ub
  rw [Submodule.finrank_map_subtype_eq] at ub
  have a0 : rk R ≤ 1+1 := (rk_prod A B).trans (Nat.add_le_add
    ((motion_size p c m).trans size) ((motion_size p c l).trans size))
  have b0 : rk S ≤ 4 := (Submodule.finrank_le _).trans dimV.le
  have e := (rk_prod R S).trans (Nat.add_le_add a0 b0)
  have h := (R.prod S).finrank_range_add_finrank_ker
  have j := (atCol x).finrank_range_add_finrank_ker
  rw [dimM] at j
  have t := (Submodule.finrank_le (LinearMap.range (atCol x))).trans dimV.le
  unfold rk at e
  omega

theorem three_pool (c : CorrectOn G T) (d : finrank ℂ D = 3)
    (col : T ≤ columnsIn D) (t : 7 ≤ finrank ℂ T) (n : Fintype.card κ ≤ 23) :
    finrank ℂ (pool G) = 3 := by
  have b := block_bound D _ T col (pool_contains G T c)
  rw [d] at b
  obtain ⟨x,hx,nx,p⟩ := regular G D T (by omega)
  have q : 0 < finrank ℂ (fiber T x) := by
    by_contra! a
    obtain ⟨R,U,P,e,l,u,v⟩ := drop c col hx nx (Submodule.finrank_eq_zero.mp (by omega))
    have r := (plane_costs e (show finrank ℂ P = 2 by omega) l).1.2.2.2.2.1 (by omega)
    omega
  obtain ⟨y,h⟩ := p q
  have e := h.budget c
  have f := output_floor G
  rw [d] at e
  omega

theorem seven_line (c : CorrectOn G T) (d : finrank ℂ D = 3)
    (col : T ≤ columnsIn D) (t : 7 ≤ finrank ℂ T) (n : Fintype.card κ ≤ 21) :
    ∃ y : V, y ≠ 0 ∧ ∀ z ∈ D, vecMulVec z y ∈ T := by
  have a := three_pool c d col t (by omega)
  obtain ⟨x,hx,nx,p⟩ := regular G D T (by omega)
  have b := fiber_bound G D T c col hx nx
  rw [d,a] at b
  obtain ⟨y,h⟩ := p (by omega)
  have e := h.budget c
  have f := output_floor G
  rw [d] at e
  rw [a] at f
  exact ⟨y,h.ny,one_fixed h c d (by omega)⟩

end Rank41.Restriction

#print axioms Rank41.Restriction.seven_line
