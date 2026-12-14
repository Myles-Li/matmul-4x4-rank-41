import TwinColumn

/-! # The missing projective direction in the reverse-column argument -/

noncomputable section
namespace Rank41.Radial
open Module Matrix Rank41.Incidence
variable {n : ℕ} (r : Radial n)

open Pencil


abbrev lastAxis := entries r.N *ᵥ r.y

theorem last_dot (u : V) : u ⬝ᵥ r.lastAxis = r.obsN u := (read_outer r.N u r.y).symm

theorem last_ne : r.lastAxis ≠ 0 := by
  intro h
  have t := r.last_dot r.e
  rw [h,dotProduct_zero,show r.obsN r.e = 1 from r.g.ne] at t
  exact zero_ne_one t

theorem last_transfer {D : Mat4} {w : V} (a : r.score w = 1) (b : r.scoreN w = 0)
    (hx : vecMul r.x D = 0) (hp : vecMul r.p D = 0) (hm : vecMul (r.move w) D = 0) :
    D = vecMulVec r.lastAxis (vecMul r.e D) := by
  change vecMul (-(r.score w • r.d + r.scoreN w • r.e)) D = 0 at hm
  rw [a,b,one_smul,zero_smul,add_zero,neg_vecMul,neg_eq_zero] at hm
  apply Matrix.vecMul_injective
  funext u
  obtain ⟨a₀,b₀,c,d,rfl⟩ := r.span4 u
  dsimp only
  rw [vecMul_vecMulVec,last_dot]
  simp only [add_vecMul,smul_vecMul,hx,hp,hm,map_add,map_smul,r.obsN_x,r.obsN_p,
    show r.obsN r.d = 0 from r.g.nd,show r.obsN r.e = 1 from r.g.ne,
    smul_zero,zero_add,smul_eq_mul,mul_one,mul_zero]

theorem last_pair {v : V} {f : r.G →ₗ[ℂ] ℂ}
    (h : ∀ u z : V, f (r.imageJ.mkQ (u,z)) = z ⬝ᵥ v)
    (M : Mat4) : pairing (vecMulVec r.lastAxis v) M = f (r.watch M) := by
  have p (a b : V) :
      pairing (vecMulVec r.lastAxis v) (vecMulVec a b) = f (r.watch (vecMulVec a b)) := by
    rw [pairing_outer,outer_apply,dotProduct_smul,last_dot,watch,LinearMap.comp_apply,
      look_outer,h,smul_dotProduct,dotProduct_comm v b,smul_eq_mul,smul_eq_mul,mul_comm]
  induction M using Matrix.induction_on with
  | h_add A B ha hb => rw [map_add,map_add,map_add,ha,hb]
  | h_std_basis i j c =>
    have e : Matrix.single i j c =
        c • vecMulVec (Pi.single i 1) (Pi.single j 1) := by
      rw [unit_outer,Matrix.smul_single,smul_eq_mul,mul_one]
    rw [e,map_smul,map_smul,map_smul,p]

def HasPair := ∃ (z : perp r.y) (u v : V), z ≠ 0 ∧ u ≠ 0 ∧ r.Aligned z u v

theorem last_row {s : Radial n} (m : r.Mirror s)
    {w : V} (a : r.score w = 1) (b : r.scoreN w = 0)
    {f} (l : r.Lost s.p w f) : s.HasPair := by
  have first (u : V) : f (r.imageJ.mkQ (u,0)) = 0 := by
    obtain ⟨B,hB⟩ := r.arbitrary_qrow m u
    have eq := congrArg f (r.watch_alternating w s.p B)
    rw [map_sub,l.2.2,l.2.1,sub_zero,m.scores.1,m.scores.2,a,b,hB,one_smul,
      zero_smul,zero_smul] at eq
    change 0 = f (r.imageJ.mkQ ((u,(0 : V)) - 0)) at eq
    rw [sub_zero] at eq
    exact eq.symm
  obtain ⟨v,hv⟩ := dot_form ((f.comp r.imageJ.mkQ).comp (LinearMap.inr ℂ V V))
  have t (y z : V) : f (r.imageJ.mkQ (y,z)) = z ⬝ᵥ v := by
    rw [show (y,z) = (y,(0 : V)) + ((0 : V),z) by simp,map_add,map_add,first,zero_add]
    exact hv z
  have nv : v ≠ 0 := by
    intro e
    apply l.1
    apply LinearMap.ext
    intro x
    obtain ⟨⟨y,z⟩,rfl⟩ := r.imageJ.mkQ_surjective x
    rw [t,e,dotProduct_zero,LinearMap.zero_apply]
  obtain ⟨p,q,d⟩ := r.vanishings l (r.last_pair t)
  obtain ⟨D,hD⟩ := r.transfer_exists q
  obtain ⟨hx,hp,hm⟩ := r.transfer_kernel m hD p d
  have k := r.transfer_word m hD (r.dir_kept _)
  have eq : trMat (r.dir s.p) = s.P := by
    have ma : r.A (vecMulVec r.x s.p) = 0 := m.scores.1
    have mn : r.N (vecMulVec r.x s.p) = 0 := m.scores.2
    simp [dir,tangent,move,lift,ma,mn,P,Pencil.tr_outer,m.sy]
  rw [eq,r.last_transfer a b hx hp hm] at k
  have he : s.y ⬝ᵥ r.lastAxis = 0 := by rw [m.sy,last_dot,obsN_x]
  exact ⟨⟨_,he⟩,v,_,fun e => r.last_ne (congrArg Subtype.val e),nv,k⟩

end Rank41.Radial

#print axioms Rank41.Radial.last_row
