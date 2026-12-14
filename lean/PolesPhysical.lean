import PolesFamily
import PolesCover

/-! # The physical input matrices on the line -/

noncomputable section
namespace Rank41.Poles
open Module Matrix Rank41.Incidence Radial Motion Extn
variable {n : ℕ} {r : Radial n}


namespace Family
variable (f : Family r)

def panel (t : ℂ) (i : Fin 6) := r.panel (f.a+t • f.b) (slot i)
def tip (i : Fin 6) := r.panel f.b (slot i)

theorem panel_runs (i : Fin 6) : Runs (fun t => f.panel t i) (wt i) (f.tip i) := by
  by_cases e : i.val < 4
  · have l : (slot i).2.1 = 0 := if_neg (by omega)
    have k : (slot i).2.2 = 0 := if_neg (by omega)
    simp only [wt,e,if_true,panel,tip,panel_apply,l,k,zero_smul,add_zero,
      surface_apply,vecMulVec_add,vecMulVec_smul,map_add,map_smul]
    exact Runs.succ _ (.const _)
  have h : i = 4 ∨ i = 5 := by omega
  rcases h with rfl|rfl
  · simp only [panel,tip,panel_four]; exact .const _
  · simp only [panel,tip,panel_five]; exact .const _

def response (t : ℂ) (i : Fin 6) := r.physical (f.a + t • f.b) (f.u t) (slot i)
def limit (i : Fin 6) := r.physical f.b f.v (slot i)

theorem response_runs (i : Fin 6) :
    Runs (fun t => f.response t i) (f.d + wt i) (f.limit i) := by
  have a := f.curve.map (word r)
  have b := (f.panel_runs i).map (read r)
  have c := (a.bilinear (LinearMap.mul ℂ (Words n)) b).map r.splitWord
  have e (t) : word r (f.u t) * read r (f.panel t i) =
      r.shot (f.a+t • f.b) (f.u t) (slot i) := by
    rw [mul_comm,panel,(f.finite t).read_shot]
  have k : word r f.v * read r (f.tip i) = r.shot f.b f.v (slot i) := by
    rw [mul_comm,tip,f.inf.read_shot]
  change Runs (fun t => r.splitWord (word r (f.u t) * read r (f.panel t i))) _
    (r.splitWord (word r f.v * read r (f.tip i))) at c
  simp only [e,k] at c
  exact c

theorem squares_runs (p : Pair) :
    Runs (fun t => Poles.squares r (f.a+t • f.b) p) (wt p.val.1 + wt p.val.2)
      (Poles.squares r f.b p) :=
  ((f.panel_runs p.val.1).map (read r)).bilinear (LinearMap.mul ℂ (Words n))
    ((f.panel_runs p.val.2).map (read r))

end Family

def syn (r : Radial n) : r.pairSpace →ₗ[ℂ] Words n →ₗ[ℂ] Mat4 where
  toFun u := (out r.F).comp (LinearMap.mulLeft ℂ (word r u))
  map_add' u v := LinearMap.ext fun w => by
    change out r.F (word r (u+v) * w) = out r.F (word r u * w) + out r.F (word r v * w)
    rw [map_add,add_mul,map_add]
  map_smul' c u := LinearMap.ext fun w => by
    change out r.F (word r (c • u) * w) = c • out r.F (word r u * w)
    rw [map_smul,smul_mul_assoc,map_smul]

theorem syn_eq (u : r.pairSpace) (w : Words n) : syn r u w = out r.F (w * word r u) := by
  rw [mul_comm]
  rfl

theorem Contact.squares_syn {b : V} {u : r.pairSpace} (p : Contact r b u) (q : Pair) :
    syn r u (squares r b q) = 0 := by
  rw [syn_eq]
  exact p.square_zero _ _

theorem Family.syn_runs (f : Family r) (w : Words n) :
    Runs (fun t => syn r (f.u t) w) f.d (syn r f.v w) :=
  (f.curve.map (syn r)).map (LinearMap.applyₗ w)

end Rank41.Poles

#print axioms Rank41.Poles.Family.response_runs
#print axioms Rank41.Poles.Family.squares_runs
#print axioms Rank41.Poles.Family.syn_runs

