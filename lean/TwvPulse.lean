import TwvSeeds

/-! # Coefficient evaluations and radial pairs -/

noncomputable section
namespace Rank41.Twv
open Module Matrix Rank41.Incidence Rank41.Radial
variable {n : ℕ} {r : Radial n}


open Rank41.Slc

abbrev Bil := V →ₗ[ℂ] V →ₗ[ℂ] Mat4

def pulse (n : ℕ) : V →ₗ[ℂ] Datum n →ₗ[ℂ] Bil where
  toFun c :=
    { toFun := fun s => s.2.flip.comp (colOuter c)
      map_add' := fun _ _ => LinearMap.ext fun _ => LinearMap.ext fun _ => rfl
      map_smul' := fun _ _ => LinearMap.ext fun _ => LinearMap.ext fun _ => rfl }
  map_add' c d := by
    apply LinearMap.ext
    intro s
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro a
    change s.2 a (vecMulVec x (c+d)) = s.2 a (vecMulVec x c) + s.2 a (vecMulVec x d)
    rw [vecMulVec_add,map_add]
  map_smul' z c := by
    apply LinearMap.ext
    intro s
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro a
    change s.2 a (vecMulVec x (z • c)) = z • s.2 a (vecMulVec x c)
    rw [vecMulVec_smul,map_smul]

theorem pulse_eq (c : V) (s : Datum n) (x a : V) :
    pulse n c s x a = s.2 a (vecMulVec x c) := rfl

theorem pulse_zero {c : V} {s : Datum n} (h : pulse n c s = 0) (x a : V) :
    s.2 a (vecMulVec x c) = 0 :=
  LinearMap.congr_fun (LinearMap.congr_fun h x) a

theorem pulse_base (t : Frame r) (u : r.pairSpace) (c : V) :
    pulse n c (t.base u) = t.res (t.A c u) :=
  LinearMap.ext fun x => LinearMap.ext fun a => t.corr_outer u a x c

theorem Compatible.switch {F : Square ℂ (Fin n)} {i j : Fin n} {T : Tensor n}
    (h : Compatible F i j T) (c d : V) :
    pulse n d (T c) = pulse n c (T d) :=
  LinearMap.ext fun x => LinearMap.ext fun a => h.2.1 c d x a

theorem radial_pair {s : Datum n} (l : Legal r.F r.i r.j s) (two : r.I.card = 2)
    (z : pulse n r.y s = 0) (a : V) :
    out r.F (diag r.F r.X (s.1 a)) = vecMulVec a (decodeRow r.F r.X s) ∧
    r.decode r.P (diag r.F r.X (s.1 a)) = vecMulVec a (decodeRow r.F r.P s) := by
  change raw r.F r.X (s.1 a) = _ ∧ _
  rw [l.2.2.2 _ (X_open r),raw_revert (P_open r) two,l.2.2.2 _ (P_open r),
    show s.2 a r.X = 0 from pulse_zero z _ _,show s.2 a r.P = 0 from pulse_zero z _ _,
    add_zero,add_zero]
  exact ⟨rfl,rfl⟩

theorem off_diag (w : Words n) (k : Fin n) (h : k ∈ r.I) :
    diag r.F r.X w k = 0 := by
  change r.F.left k r.X * _ = _
  rw [r.silent k h,zero_mul]

theorem radial_rows {s : Datum n} (l : Legal r.F r.i r.j s) (two : r.I.card = 2)
    (z : pulse n r.y s = 0) :
    (decodeRow r.F r.X s, decodeRow r.F r.P s) ∈ r.E := by
  intro a _
  exact ⟨_,off_diag (s.1 a),radial_pair l two z a⟩

end Rank41.Twv

#print axioms Rank41.Twv.pulse_base
#print axioms Rank41.Twv.radial_rows
