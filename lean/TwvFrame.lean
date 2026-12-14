import DecodedLayer

/-! # A normalized family of paired input slices -/

noncomputable section
namespace Rank41.Twv
open Module Matrix Rank41.Incidence Rank41.Radial
variable {n : ℕ} {r : Radial n}


theorem full_kernel (h : finrank ℂ r.simult = 12) :
    r.simult = r.realWords :=
  (Submodule.eq_of_le_of_finrank_le r.real_sub (by rw [r.dim_real,h])).symm

/-- Normalization by a bijective member is used only in the square cases. -/
structure Frame (r : Radial n) where
  cov : r.Covered
  small : finrank ℂ r.simult = 12
  b : V
  ok : Function.Bijective (r.slice b)

namespace Frame
variable (t : Frame r)

def unit := LinearEquiv.ofBijective _ t.ok

def A : V →ₗ[ℂ] End ℂ r.pairSpace where
  toFun c := t.unit.symm.toLinearMap.comp (r.slice c)
  map_add' c d := by
    apply LinearMap.ext
    intro u
    change t.unit.symm (r.pairedGrid u (c + d)) =
      t.unit.symm (r.pairedGrid u c) + t.unit.symm (r.pairedGrid u d)
    rw [map_add,map_add]
  map_smul' z c := by
    apply LinearMap.ext
    intro u
    change t.unit.symm (r.pairedGrid u (z • c)) = z • t.unit.symm (r.pairedGrid u c)
    rw [map_smul,map_smul]

theorem normalized (u : r.pairSpace) : t.A t.b u = u :=
  t.unit.symm_apply_apply u

theorem read (c : V) (u : r.pairSpace) : r.slice t.b (t.A c u) = r.slice c u :=
  t.unit.apply_symm_apply _

theorem read_y (u : r.pairSpace) : t.A r.y u = 0 := by
  apply t.ok.1
  rw [t.read,map_zero]
  exact r.grid_y u

theorem row (c : V) (u : r.pairSpace) :
    vecMul t.b (t.A c u).val = vecMul c u.val :=
  congrArg (fun s : r.E => s.val.1) (t.read c u)

theorem other (c : V) (u : r.pairSpace) :
    vecMul t.b (r.mate (t.A c u)) = vecMul c (r.mate u) :=
  congrArg (fun s : r.E => s.val.2) (t.read c u)

/-- A surface direction and its error on the normalizing slice. -/
def atom (r : Radial n) (c x : V) : r.pairSpace →ₗ[ℂ] Words n :=
  (send r.F (r.surface c x)).comp r.pairSpace.subtype

def diff (c x : V) : r.pairSpace →ₗ[ℂ] Words n :=
  atom r c x - (atom r t.b x).comp (t.A c)

theorem diff_eq (c x : V) (u : r.pairSpace) :
    t.diff c x u = send r.F (r.surface c x) u.val -
      send r.F (r.surface t.b x) (t.A c u).val := rfl

theorem diff_mem (c x : V) (u : r.pairSpace) : t.diff c x u ∈ r.realWords := by
  rw [← full_kernel t.small,t.diff_eq]
  have y (v : r.pairSpace) := r.pair_rows (r.mate_eq v)
  rw [Submodule.mem_inf]
  constructor
  · rw [r.memS,map_sub,recover _ r.correct,recover _ r.correct,
      r.surface_mul _ _ _ (y u).1,r.surface_mul _ _ _ (y (t.A c u)).1,t.row,sub_self]
    exact ⟨rfl,fun i hi => by rw [Pi.sub_apply,send_apply,send_apply,
      r.surface_off t.cov _ _ _ (r.silent _ hi),r.surface_off t.cov _ _ _ (r.silent _ hi),
      zero_mul,zero_mul,sub_zero]⟩
  · rw [LinearMap.mem_ker,map_sub,r.exchange_pair (r.mate_eq u) _ (r.surface_off t.cov _ _),
      r.exchange_pair (r.mate_eq _) _ (r.surface_off t.cov _ _),
      r.surface_mul _ _ _ (y _).2,r.surface_mul _ _ _ (y _).2,t.other,sub_self]

def G (c x : V) : r.pairSpace →ₗ[ℂ] Mat4 :=
  ((send r.F r.X).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr r.xinj)).choose.comp (t.diff c x)

theorem decode_diff (c x : V) (u : r.pairSpace) :
    vecMul r.y (t.G c x u) = 0 ∧ send r.F r.X (t.G c x u) = t.diff c x u := by
  obtain ⟨M,hM,eM⟩ := r.in_real.mp (t.diff_mem c x u)
  have k : t.G c x u = M := by
    rw [G,LinearMap.comp_apply,← eM]
    exact LinearMap.congr_fun ((send r.F r.X).exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.mpr r.xinj)).choose_spec M
  rw [k]
  exact ⟨hM,eM⟩

theorem split (c x : V) (u : r.pairSpace) :
    send r.F (r.surface c x) u.val =
      send r.F (r.surface t.b x) (t.A c u).val + send r.F r.X (t.G c x u) := by
  rw [(t.decode_diff c x u).2,t.diff_eq,add_sub_cancel]

end Frame

end Rank41.Twv

#print axioms Rank41.Twv.Frame.diff_mem
#print axioms Rank41.Twv.Frame.split
