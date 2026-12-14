import RowRelations
import RankControl

/-! # Coordinates for paired inputs over three free rows -/

noncomputable section
namespace Rank41.Radial
open Module Matrix Rank41.Incidence
variable {n : ℕ} (r : Radial n)


theorem mate_exists :
    ∃ m : r.pairSpace →ₗ[ℂ] M4 ℂ, ∀ B : r.pairSpace, send r.F r.X (m B) = send r.F r.P B := by
  obtain ⟨m,hm⟩ := (send r.F r.X).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr r.xinj)
  refine ⟨(m.comp (send r.F r.P)).comp r.pairSpace.subtype,?_⟩
  intro B
  obtain ⟨C,h⟩ := (r.pair_mem _).mp B.property
  change send r.F r.X (m (send r.F r.P B)) = _
  rw [← h,show m (send r.F r.X C) = C from LinearMap.congr_fun hm C]

def mate := r.mate_exists.choose

theorem mate_eq (B : r.pairSpace) : send r.F r.X (r.mate B) = send r.F r.P B :=
  r.mate_exists.choose_spec B

def pairedGrid : r.pairSpace →ₗ[ℂ] V →ₗ[ℂ] r.E where
  toFun B := (B.val.vecMulLinear.prod (r.mate B).vecMulLinear).codRestrict r.E
    (r.paired_rows (r.mate_eq B))
  map_add' B C := by
    apply LinearMap.ext
    intro z
    apply Subtype.ext
    change (vecMul z (B.val+C.val),vecMul z (r.mate (B+C))) =
      (vecMul z B.val + vecMul z C.val,vecMul z (r.mate B) + vecMul z (r.mate C))
    rw [map_add,vecMul_add,vecMul_add]
  map_smul' a B := by
    apply LinearMap.ext
    intro z
    apply Subtype.ext
    change (vecMul z (a • B.val),vecMul z (r.mate (a • B))) =
      (a • vecMul z B.val,a • vecMul z (r.mate B))
    rw [map_smul,vecMul_smul,vecMul_smul]

theorem v_ne : r.v ≠ 0 := by
  intro hz
  have h := r.yv
  rw [hz,dotProduct_zero] at h
  exact zero_ne_one h

def basis := finBasisOfFinrankEq ℂ (perp r.v) (perp_dim r.v_ne)

abbrev grid := Fin 3 → r.E

def placed : r.pairSpace →ₗ[ℂ] r.grid :=
  LinearMap.pi fun i => (LinearMap.applyₗ (r.basis i).val).comp r.pairedGrid

theorem test_all {T : V →ₗ[ℂ] r.E} (h : T r.y = 0)
    (v : ∀ i, T (r.basis i).val = 0) : T = 0 := by
  have z : T.domRestrict (perp r.v) = 0 := r.basis.ext v
  apply LinearMap.ext
  intro u
  have a : u - (r.v ⬝ᵥ u) • r.y ∈ perp r.v := by
    change r.v ⬝ᵥ (u - (r.v ⬝ᵥ u) • r.y) = 0
    rw [dotProduct_sub,dotProduct_smul,dotProduct_comm r.v r.y,r.yv,smul_eq_mul,
      mul_one,sub_self]
  have b : T (u - (r.v ⬝ᵥ u) • r.y) = 0 := LinearMap.congr_fun z ⟨_,a⟩
  rw [map_sub,map_smul,h,smul_zero,sub_zero] at b
  exact b

theorem grid_y (B : r.pairSpace) : r.pairedGrid B r.y = 0 :=
  Subtype.ext (Prod.ext (r.pair_rows (r.mate_eq B)).1 (r.pair_rows (r.mate_eq B)).2)

theorem placed_inj : Function.Injective r.placed := by
  apply (injective_iff_map_eq_zero _).mpr
  intro B h
  have e := r.test_all (r.grid_y B) (fun i => congrFun h i)
  apply Subtype.ext
  ext i j
  have z : vecMul (Pi.single i 1) B.val = 0 := congrArg
    (fun w : V →ₗ[ℂ] r.E => (w (Pi.single i 1)).val.1) e
  simpa using congrFun z j

abbrev cokernel := r.grid ⧸ LinearMap.range r.placed

theorem dim_cokernel :
    finrank ℂ r.cokernel + finrank ℂ r.pairSpace = 3 * finrank ℂ r.E := by
  have q := (LinearMap.range r.placed).finrank_quotient_add_finrank
  have d : finrank ℂ r.grid = 3 * finrank ℂ r.E := by
    simp [grid,Module.finrank_pi_fintype]
  rw [LinearMap.finrank_range_of_inj r.placed_inj,d] at q
  exact q

def stripe (z : perp r.y) : r.E →ₗ[ℂ] r.grid :=
  LinearMap.pi fun i => (z.val ⬝ᵥ (r.basis i).val) • LinearMap.id

def cut (z : perp r.y) : r.E →ₗ[ℂ] r.cokernel :=
  (LinearMap.range r.placed).mkQ.comp (r.stripe z)

theorem cut_sub (a b : perp r.y) (μ : ℂ) (w : r.E) :
    r.cut (b - μ • a) w = r.cut b w - μ • r.cut a w := by
  unfold cut
  simp only [LinearMap.comp_apply,← map_smul,← map_sub]
  rw [map_smul (r.stripe a)]
  congr 1
  funext i
  let z := (r.basis i).val
  change ((b.val - μ • a.val) ⬝ᵥ z) • w =
    (b.val ⬝ᵥ z) • w - μ • ((a.val ⬝ᵥ z) • w)
  rw [sub_dotProduct,smul_dotProduct,smul_eq_mul]
  apply Subtype.ext
  change (_ - _) • w.val = _ • w.val - μ • (_ • w.val)
  rw [sub_smul,mul_smul]

end Rank41.Radial

#print axioms Rank41.Radial.dim_cokernel
#print axioms Rank41.Radial.cut_sub
