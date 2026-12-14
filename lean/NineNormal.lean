import NineChoice

/-! # A fixed normal to the combined row support -/

noncomputable section
namespace Rank41.Nine
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv
open CoefficientRankSum RectangularCompletion

variable {r s : Radial 40} {t : Twv.Frame r}


def Silent (F : Square ℂ (Fin 40)) (i j : Fin 40) (q : V) :=
  q ≠ 0 ∧ ∀ a : V, OpenSlot F i j (vecMulVec a q)

theorem silent_exists (m : r.Mirror s) (h : ¬ s.BroadColumns) :
    ∃ q, Silent r.F r.i r.j q := by
  let L := cols (entries s.A) ⊔ cols (entries s.N)
  obtain ⟨u,_,k⟩ := SetLike.not_le_iff_exists.mp (show ¬ (⊤ : Submodule ℂ V) ≤ L from
    fun e => h (top_unique e))
  obtain ⟨q,b,y⟩ := separate_vec k
  refine ⟨q,fun x => b (by rw [x,dotProduct_zero]),fun a => ?_⟩
  have f (i) (l : cols (entries (s.F.left i)) ≤ L) : r.F.left i (vecMulVec a q) = 0 := by
    have d : s.F.left i (vecMulVec q a) = 0 := by
      rw [read_outer,dotProduct_comm]
      exact y _ (l ⟨a,rfl⟩)
    rwa [m.left,tr_outer] at d
  exact ⟨m.fi ▸ f s.i le_sup_left,m.fj ▸ f s.j le_sup_right⟩

theorem silent_free {q : V} (h : Silent r.F r.i r.j q) : FreeRow r.y q := by
  apply free_row_iff.mpr
  rintro v
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp v
  have p := (h.2 r.d).1
  rw [vecMulVec_smul,map_smul,show r.F.left r.i _ = 1 from r.g.ad,smul_eq_mul,mul_one] at p
  exact h.1 (by rw [p,zero_smul])

theorem span_silent (m : r.Mirror s) {q : V} (h : Silent r.F r.i r.j q) :
    ∃ a b : ℂ, b ≠ 0 ∧ q = a • r.y + b • s.p := by
  have u : s.obs q = 0 := by
    change s.F.left s.i (vecMulVec q s.y) = 0
    rw [m.left,m.fi,m.sy,tr_outer];exact (h.2 _).1
  have v : s.obsN q = 0 := by
    change s.F.left s.j (vecMulVec q s.y) = 0
    rw [m.left,m.fj,m.sy,tr_outer];exact (h.2 _).2
  obtain ⟨a,b,c,d,e⟩ := s.span4 q
  simp only [← e,map_add,map_smul,s.obs_x,s.obs_p,
    show s.obs s.d = 1 from s.g.ad,show s.obs s.e = 0 from s.g.ae,
    smul_eq_mul,mul_zero,zero_add,mul_one,add_zero] at u
  subst c
  rw [zero_smul,add_zero] at e
  simp only [← e,map_add,map_smul,s.obsN_x,s.obsN_p,
    show s.obsN s.e = 1 from s.g.ne,smul_eq_mul,mul_zero,zero_add,mul_one] at v
  subst d
  rw [zero_smul,add_zero,m.sx] at e
  exact ⟨a,b,fun z => free_row_iff.mp (silent_free h)
    (Submodule.mem_span_singleton.mpr ⟨a,by simpa [z] using e⟩),e.symm⟩

theorem plane_eq (m : r.Mirror s) {q : V} (h : Silent r.F r.i r.j q) :
    r.onPlane q = r.onPlane s.p := by
  obtain ⟨a,b,l,e⟩ := span_silent m h
  ext u
  change r.pairedGrid u q = 0 ↔ r.pairedGrid u s.p = 0
  rw [e,map_add,map_smul,map_smul,show r.pairedGrid u r.y = 0 from r.grid_y u,
    smul_zero,zero_add,smul_eq_zero]
  exact or_iff_right l

end Rank41.Nine

#print axioms Rank41.Nine.silent_exists
#print axioms Rank41.Nine.span_silent
#print axioms Rank41.Nine.plane_eq
