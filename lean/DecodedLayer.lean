import NormalPlane

/-! # Words with ordinary row responses -/

noncomputable section
namespace Rank41.Radial
open Module Matrix Rank41.Incidence
variable {n : ℕ} (r : Radial n)

open Motion


def readOut : Mat4 →ₗ[ℂ] Words n →ₗ[ℂ] Mat4 where
  toFun := r.decode
  map_add' M N := by
    apply LinearMap.ext
    intro w
    change out r.F (r.scale (M+N) w) = out r.F (r.scale M w) + out r.F (r.scale N w)
    rw [← map_add]
    congr 1
    funext i
    simp [add_div,add_mul]
  map_smul' c M := by
    apply LinearMap.ext
    intro w
    change out r.F (r.scale (c • M) w) = c • out r.F (r.scale M w)
    rw [← map_smul]
    congr 1
    funext i
    simp [mul_div_assoc,mul_assoc]

theorem readOut_apply (M : Mat4) (w : Words n) : r.readOut M w = r.decode M w := rfl

theorem read_X {w : Words n} (h : w ∈ r.S) : r.readOut r.X w = 0 := by
  obtain ⟨m,a⟩ := (r.memS w).mp h
  have s : r.scale r.X w = w := by
    funext i
    by_cases k : r.F.left i r.X = 0
    · rw [scale_apply,a i ((mem_zeros _ _).mpr k),mul_zero]
    rw [scale_apply,div_self k,one_mul]
  change out r.F (r.scale r.X w) = 0
  rwa [s]

theorem read_panel {w : Words n} (h : w ∈ r.simult) (b : V) (t : T) :
    r.decode (r.panel b t) w = r.decode (r.surface b t.1) w := by
  change r.readOut (r.panel b t) w = _
  rw [panel_apply,map_add,map_add,map_smul,map_smul,LinearMap.add_apply,
    LinearMap.add_apply,LinearMap.smul_apply,LinearMap.smul_apply,r.read_X h.1,
    show r.readOut r.P w = 0 from h.2,smul_zero,smul_zero,zero_add,add_zero]
  rfl

abbrev unit0 : V := Pi.single 0 1

def signal (b : V) : Words n →ₗ[ℂ] V :=
  (probe (LinearMap.proj 0)).comp (r.decode (r.surface b unit0))

def residual (b a : V) : Words n →ₗ[ℂ] Mat4 :=
  r.decode (r.surface b a) - (rowOuter a).comp (r.signal b)

def layer : Submodule ℂ (Words n) :=
  r.simult ⊓ ⨅ b, ⨅ a, LinearMap.ker (r.residual b a)

theorem layer_sub : r.layer ≤ r.simult := inf_le_left

theorem layer_iff {w : Words n} : w ∈ r.layer ↔
    w ∈ r.simult ∧ ∀ b a : V, r.decode (r.surface b a) w = vecMulVec a (r.signal b w) := by
  simp only [layer,Submodule.mem_inf,Submodule.mem_iInf,LinearMap.mem_ker,residual,
    LinearMap.sub_apply,LinearMap.comp_apply,rowOuter_apply,sub_eq_zero]

theorem signal_of {w : Words n} {b v : V}
    (h : ∀ a : V, r.decode (r.surface b a) w = vecMulVec a v) : r.signal b w = v := by
  rw [signal,LinearMap.comp_apply,h,probe_outer]
  simp [unit0]

theorem base_signal (g : r.Covered) {B : Mat4} (hy : vecMul r.y B = 0) (b : V) :
    r.signal b (send r.F r.X B) = vecMul b B :=
  r.signal_of fun a => by rw [r.decode_x _ (r.surface_off g _ _),r.surface_mul _ _ _ hy]

theorem base_sub (g : r.Covered) : r.realWords ≤ r.layer := by
  intro w hw
  refine r.layer_iff.mpr ⟨r.real_sub hw,?_⟩
  obtain ⟨B,hy,rfl⟩ := r.in_real.mp hw
  intro b a
  rw [r.base_signal g hy,r.decode_x _ (r.surface_off g _ _),r.surface_mul _ _ _ hy]

theorem read_layer {w : Words n} (h : w ∈ r.layer) (b : V) (t : T) :
    r.decode (r.panel b t) w = vecMulVec t.1 (r.signal b w) :=
  (r.read_panel (r.layer_sub h) _ _).trans ((r.layer_iff.mp h).2 _ _)

end Rank41.Radial

#print axioms Rank41.Radial.read_panel
#print axioms Rank41.Radial.base_sub
#print axioms Rank41.Radial.read_layer
