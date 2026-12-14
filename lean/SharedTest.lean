import ThreeLanes

/-! # Tests common to the two radial constraints -/

noncomputable section
namespace Rank41.Radial
open Module Matrix Rank41.Incidence
variable {n : ℕ} (r : Radial n)

open Restriction Pencil

open Filter Topology
open scoped Matrix.Norms.Elementwise



def sharedTest (q : V) : ((r.G ⧸ LinearMap.range (r.watchMove q)) →ₗ[ℂ] ℂ) →ₗ[ℂ] Mat4 :=
  entries.comp (((r.shadowQ q).comp r.watch).lcomp ℂ ℂ)

theorem sharedTest_eval (q : V) (v : (r.G ⧸ LinearMap.range (r.watchMove q)) →ₗ[ℂ] ℂ)
    (M : Mat4) : pairing (r.sharedTest q v) M = v (r.shadowQ q (r.watch M)) := by
  rw [sharedTest,LinearMap.comp_apply,pairing_entries]
  rfl

theorem sharedTest_inj (q : V) : Function.Injective (r.sharedTest q) := by
  intro u v h
  apply LinearMap.ext
  intro z
  obtain ⟨l,rfl⟩ := (LinearMap.range (r.watchMove q)).mkQ_surjective z
  obtain ⟨⟨a,b⟩,rfl⟩ := r.imageJ.mkQ_surjective l
  let M := vecMulVec r.d a + vecMulVec r.e b
  have g : r.look M = (a,b) := by
    rw [show M = _ + _ from rfl,map_add,look_outer,look_outer,
      show r.obs r.d = 1 from r.g.ad,show r.obs r.e = 0 from r.g.ae,
      show r.obsN r.d = 0 from r.g.nd,show r.obsN r.e = 1 from r.g.ne,
      one_smul,one_smul,zero_smul,zero_smul]
    simp
  rw [← g]
  exact (r.sharedTest_eval q u M).symm.trans ((congrArg (fun B => pairing B M) h).trans
    (r.sharedTest_eval q v M))

variable {r s : Radial n}

theorem Mirror.common {C : Mat4} (m : r.Mirror s)
    (a : r.VanishesOn C r.P) (b : r.VanishesOn C (r.dir s.p)) (hp : vecMul r.p C = 0) :
    ∃ B : s.pairSpace, B.val = C ∧ B ∈ s.onPlane r.p ∧ ∃ D, s.LiftsTo C (trMat r.P) D := by
  obtain ⟨P,p⟩ := r.transfer_exists a
  obtain ⟨Q,q⟩ := r.transfer_exists b
  have eq : trMat (r.dir s.p) = s.P := by
    have ma : r.A (vecMulVec r.x s.p) = 0 := m.scores.1
    have mn : r.N (vecMulVec r.x s.p) = 0 := m.scores.2
    simp [dir,tangent,move,lift,ma,mn,Pencil.tr_outer,Radial.P,m.sy]
  have e := r.transfer_word m q (r.dir_kept _)
  rw [eq] at e
  let B : s.pairSpace := ⟨C,(s.pair_mem _).mpr ⟨Q,e⟩⟩
  have mq : s.mate B = Q := s.xinj ((s.mate_eq B).trans e.symm)
  refine ⟨B,rfl,s.onPlane_iff.mpr ⟨hp,?_⟩,P,r.transfer_word m p (r.g.pure_respects r.pure)⟩
  rw [mq]
  exact (r.transfer_kernel m q a b).2.1

theorem Mirror.common_mem (m : r.Mirror s)
    (v : (r.G ⧸ LinearMap.range (r.watchMove s.p)) →ₗ[ℂ] ℂ) :
    ∃ B : s.pairSpace, B.val = r.sharedTest s.p v ∧ B ∈ s.onPlane r.p ∧
      ∃ D, s.LiftsTo (r.sharedTest s.p v) (trMat r.P) D := by
  apply m.common
  · intro w hw
    rw [sharedTest_eval,r.watch_zero ((r.J_mem _).mpr ⟨_,hw,rfl⟩),map_zero,map_zero]
  · intro w hw
    rw [sharedTest_eval]
    have k : r.shadowQ s.p (r.watch (r.decode (r.dir s.p) w)) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr ⟨r.both.mkQ ⟨w,hw⟩,rfl⟩
    rw [k,map_zero]
  apply dot_tests
  intro b
  rw [dotProduct_comm,← dotProduct_mulVec,← pairing_outer,sharedTest_eval,watch,LinearMap.comp_apply,
    look_p,map_zero,map_zero,map_zero]

def jointPlane (r s : Radial n) : Submodule ℂ Mat4 :=
  (s.onPlane r.p).map s.pairSpace.subtype

theorem jointPlane_dim (r s : Radial n) :
    finrank ℂ (r.jointPlane s) = finrank ℂ (s.onPlane r.p) := by
  rw [jointPlane,Submodule.finrank_map_subtype_eq]

theorem shared_rank (r : Radial n) (q : V) :
    rk (r.sharedTest q) + rk (r.watchMove q) = finrank ℂ r.G := by
  rw [rk,LinearMap.finrank_range_of_inj (r.sharedTest_inj q),finrank_linearMap,finrank_self,mul_one]
  exact (LinearMap.range (r.watchMove q)).finrank_quotient_add_finrank

end Rank41.Radial

#print axioms Rank41.Radial.sharedTest_inj
#print axioms Rank41.Radial.Mirror.common
