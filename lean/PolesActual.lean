import PolesLine
import PolesOblique

/-! # The true space of paired rows -/

noncomputable section
namespace Rank41.Poles
open Module Matrix Rank41.Incidence Radial Motion Extn
variable {n : ℕ} {r : Radial n}


open Pencil

def actual (r : Radial n) : Submodule ℂ r.E := ⨆ b, LinearMap.range (r.slice b)

theorem actual_mem (b : V) (u : r.pairSpace) : r.slice b u ∈ actual r :=
  le_iSup (fun b => LinearMap.range (r.slice b)) b ⟨u,rfl⟩

def action (r : Radial n) : V →ₗ[ℂ] r.pairSpace →ₗ[ℂ] actual r where
  toFun b := (r.slice b).codRestrict (actual r) (actual_mem b)
  map_add' b c := LinearMap.ext fun u => Subtype.ext ((r.pairedGrid u).map_add b c)
  map_smul' t b := LinearMap.ext fun u => Subtype.ext ((r.pairedGrid u).map_smul t b)

theorem in_kernel (b : V) : LinearMap.ker (action r b) = r.onPlane b := by
  ext u
  simp only [onPlane,LinearMap.mem_ker]
  exact ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩

theorem actual_pos (f : 0 < finrank ℂ r.pairSpace) : 0 < finrank ℂ (actual r) := by
  by_contra! z
  have eq := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero z)
  have : Nontrivial r.pairSpace := finrank_pos_iff.mp f
  obtain ⟨u,nu⟩ := exists_ne (0 : r.pairSpace)
  apply nu
  apply r.placed_inj
  rw [map_zero]
  funext i
  have k := actual_mem (r.basis i).val u
  rw [eq,Submodule.mem_bot] at k
  exact k

theorem actual_bound (z : ¬r.HasPair) (large : finrank ℂ (actual r) < finrank ℂ r.pairSpace) :
    4 ≤ finrank ℂ r.pairSpace := by
  let : AddCommGroup (actual r) := Module.addCommMonoidToAddCommGroup ℂ
  let W : r.pairSpace →ₗ[ℂ] (Fin 3 → actual r) := LinearMap.pi fun i => action r (r.basis i).val
  have inj : Function.Injective W := by
    intro x y e
    apply r.placed_inj
    exact funext fun i => congrArg Subtype.val (congrFun e i)
  let K : Submodule ℂ (Fin 3 → actual r) := LinearMap.range W
  let L (a : perp r.y) : actual r →ₗ[ℂ] (Fin 3 → actual r) :=
    LinearMap.pi fun i => (a.val ⬝ᵥ (r.basis i).val) • LinearMap.id
  let Q (a : perp r.y) : actual r →ₗ[ℂ] ((Fin 3 → actual r) ⧸ K) := K.mkQ.comp (L a)
  have lin (a b : perp r.y) (t : ℂ) (u : actual r) :
      Q (b-t • a) u = Q b u - t • Q a u := by
    have e : L (b-t • a) u = L b u + (-t) • L a u := by
      funext i
      change ((b.val-t • a.val) ⬝ᵥ (r.basis i).val) • u =
        (b.val ⬝ᵥ (r.basis i).val) • u + (-t) • (a.val ⬝ᵥ (r.basis i).val) • u
      rw [sub_dotProduct,smul_dotProduct,smul_eq_mul,sub_eq_add_neg,add_smul,← neg_mul,mul_smul]
    simp only [Q,LinearMap.comp_apply,e,map_add,map_smul]
    rw [neg_smul,sub_eq_add_neg]
  have free (a : perp r.y) (na : a ≠ 0) : Function.Injective (Q a) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro u e
    obtain ⟨x,hx⟩ := (Submodule.Quotient.mk_eq_zero K).mp e
    have h : r.cut a u.val = 0 := by
      apply (Submodule.Quotient.mk_eq_zero _).mpr
      exact ⟨x,funext fun i => congrArg Subtype.val (congrFun hx i)⟩
    by_contra nu
    have nw : u.val ≠ 0 := fun h => nu (Subtype.ext h)
    exact z ⟨a,_,_,na,r.first_ne na nw h,r.cut_zero h⟩
  have d := LinearPencil.three_inputs Q lin free (actual_pos (by omega))
    (perp_dim r.g.toFrame.right_ne)
  have dk := K.finrank_quotient_add_finrank
  have w : finrank ℂ K = finrank ℂ r.pairSpace := LinearMap.finrank_range_of_inj inj
  have s : finrank ℂ (Fin 3 → actual r) = 3 * finrank ℂ (actual r) := by simp [Module.finrank_pi_fintype]
  rw [w,s] at dk
  omega

end Rank41.Poles

#print axioms Rank41.Poles.actual_bound

