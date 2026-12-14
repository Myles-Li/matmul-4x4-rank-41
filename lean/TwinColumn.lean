import TwinAxis
import TwinLost
import ColumnBound
import TwoRows

/-! # A reverse column forced by the two motions -/

noncomputable section
namespace Rank41.Radial
open Module Matrix Rank41.Incidence
variable {n : ℕ} (r : Radial n)


theorem watch_pair {t : ℂ} {v : V} {f : r.G →ₗ[ℂ] ℂ}
    (h : ∀ u z : V, f (r.imageJ.mkQ (u,z)) = (u + t • z) ⬝ᵥ v)
    (M : Mat4) : pairing (vecMulVec (r.axis t) v) M = f (r.watch M) := by
  have p (a b : V) :
      pairing (vecMulVec (r.axis t) v) (vecMulVec a b) = f (r.watch (vecMulVec a b)) := by
    rw [pairing_outer,outer_apply,dotProduct_smul,axis_dot,watch,LinearMap.comp_apply,
      look_outer,h,smul_smul,← add_smul,smul_dotProduct,dotProduct_comm v b,smul_eq_mul,
      smul_eq_mul,mul_comm]
  induction M using Matrix.induction_on with
  | h_add A B ha hb => rw [map_add,map_add,map_add,ha,hb]
  | h_std_basis i j c =>
    have e : Matrix.single i j c =
        c • vecMulVec (Pi.single i 1) (Pi.single j 1) := by
      rw [unit_outer,Matrix.smul_single,smul_eq_mul,mul_one]
    rw [e,map_smul,map_smul,map_smul,p]

theorem vanishings {q w : V} {f} (l : r.Lost q w f) {C : Mat4}
    (a : ∀ M, pairing C M = f (r.watch M)) :
    r.VanishesOn C r.P ∧ r.VanishesOn C (r.dir q) ∧ r.VanishesOn C (r.dir w) := by
  refine ⟨?_,?_,?_⟩
  · intro z hz
    rw [a,r.watch_zero ((r.J_mem _).mpr ⟨_,hz,rfl⟩),map_zero]
  · intro z hz
    rw [a]
    exact l.2.1 (r.both.mkQ ⟨z,hz⟩)
  · intro z hz
    rw [a]
    exact l.2.2 (r.both.mkQ ⟨z,hz⟩)

def across {s : Radial n} (m : r.Mirror s) (t : ℂ) : perp s.y :=
  ⟨r.axis t,by
    change s.y ⬝ᵥ r.axis t = 0
    rw [m.sy,axis_dot,obs_x,obsN_x,mul_zero,add_zero]⟩

theorem lost_row {s : Radial n} (m : r.Mirror s) {t : ℂ}
    {w : V} (a : r.score w = -t) (b : r.scoreN w = 1)
    {f} (l : r.Lost s.p w f) :
    ∃ u ∈ s.slots (r.across m t), u ≠ (0 : V) ∧
      ∀ y z : V, f (r.imageJ.mkQ (y,z)) = (y + t • z) ⬝ᵥ u := by
  obtain ⟨u,hu,e⟩ := r.lost_dot m a b l
  obtain ⟨p,q,d⟩ := r.vanishings l (r.watch_pair e)
  obtain ⟨D,hD⟩ := r.transfer_exists q
  obtain ⟨v,rfl⟩ := r.transfer_axis m a b hD p d
  refine ⟨u,⟨v,?_⟩,hu,e⟩
  have k := r.transfer_word m hD (r.dir_kept _)
  have eq : trMat (r.dir s.p) = s.P := by
    have ma : r.A (vecMulVec r.x s.p) = 0 := m.scores.1
    have mn : r.N (vecMulVec r.x s.p) = 0 := m.scores.2
    simp [dir,tangent,move,lift,ma,mn,P,Pencil.tr_outer,m.sy]
  rw [eq] at k
  exact k

theorem twin_column {s : Radial n} (m : r.Mirror s) {t : ℂ}
    (see : Pencil.Sees s.F (r.axis t)) {w : V} (a : r.score w = -t) (b : r.scoreN w = 1)
    {f} (l : r.Lost s.p w f) : s.HasColumn 0 := by
  obtain ⟨u,⟨v,al⟩,hu,_⟩ := r.lost_row m a b l
  exact ⟨r.across m t,u,v,fun e => r.axis_ne t (congrArg Subtype.val e),hu,al,(see u hu).le⟩

theorem reverse_column {s : Radial n} (m : r.Twin s)
    (size : 4 * finrank ℂ r.Q < 3 * finrank ℂ r.G) : s.HasColumn 0 := by
  obtain ⟨t,h⟩ := m.sees
  obtain ⟨u,v,d⟩ := m.front.row
  obtain ⟨w,hw⟩ := d.onto (-t,1)
  obtain ⟨f,l⟩ := r.lost_exists (q := s.p) m.front m.scores w size
  exact r.twin_column m.toMirror h (congrArg Prod.fst hw) (congrArg Prod.snd hw) l

theorem reverse_bound {s : Radial n} (m : r.Twin s)
    (size : 4 * finrank ℂ r.Q < 3 * finrank ℂ r.G) : 40 + finrank ℂ s.J < n + 7 := by
  by_contra! h
  have t := (s.column_limit (r.reverse_column m size) h).1
  omega

end Rank41.Radial

#print axioms Rank41.Radial.reverse_column
#print axioms Rank41.Radial.reverse_bound
