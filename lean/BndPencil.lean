import BndGraph

/-! # Binary pencils on the shared row kernel -/

noncomputable section
namespace Rank41.Radial.Bnd
open Module Matrix Rank41.Incidence Restriction Pencil

variable {r s : Radial 40}

section
variable {X Y : Type} [AddCommMonoid X] [Module ℂ X]
    [AddCommMonoid Y] [Module ℂ Y]

theorem miss (A : X →ₗ[ℂ] Y) (h : finrank ℂ (LinearMap.range A) < finrank ℂ Y) :
    ∃ l : Y →ₗ[ℂ] ℂ, l ≠ 0 ∧ ∀ x, l (A x) = 0 := by
  let : AddCommGroup Y := Module.addCommMonoidToAddCommGroup ℂ
  obtain ⟨y,hy⟩ : ∃ y, y ∉ LinearMap.range A := by
    by_contra! b
    have k : LinearMap.range A = ⊤ := top_unique (fun x _ => b x)
    rw [k,finrank_top] at h
    exact lt_irrefl _ h
  obtain ⟨l,nl,k⟩ := Submodule.exists_le_ker_of_notMem hy
  exact ⟨l,fun e => nl (LinearMap.congr_fun e y),fun x => k ⟨x,rfl⟩⟩

end

def left (r : Radial 40) := r.imageJ.mkQ.comp (LinearMap.inl ℂ V V)
def right (r : Radial 40) := r.imageJ.mkQ.comp (LinearMap.inr ℂ V V)

theorem left_ker (p : r.Covered) : r.W ≤ LinearMap.ker (left r) := by
  intro x hx
  exact (Submodule.Quotient.mk_eq_zero _).mpr (r.joined_le p ⟨hx,r.W.zero_mem⟩)

theorem right_ker (p : r.Covered) : r.W ≤ LinearMap.ker (right r) := by
  intro x hx
  exact (Submodule.Quotient.mk_eq_zero _).mpr (r.joined_le p ⟨r.W.zero_mem,hx⟩)

def At (r : Radial 40) (t : ℂ) (f : r.G →ₗ[ℂ] ℂ) (v : V) :=
    ∀ u z : V, f (r.imageJ.mkQ (u,z)) = (u + t • z) ⬝ᵥ v

theorem finite_root {t : ℂ}
    (h : finrank ℂ (LinearMap.range (right r - t • left r)) < finrank ℂ r.G) :
    ∃ (f : r.G →ₗ[ℂ] ℂ) (v : V), f ≠ 0 ∧ v ≠ 0 ∧ At r t f v := by
  obtain ⟨f,nf,k⟩ := miss _ h
  obtain ⟨v,hv⟩ := dot_form (f.comp (left r))
  have atv (u z : V) : f (r.imageJ.mkQ (u,z)) = (u + t • z) ⬝ᵥ v := by
    have e : (u,z) = (u+t • z,0) + ((0,z) - t • (z,0)) := Prod.ext (by simp) (by simp)
    rw [e,map_add,map_sub,map_smul,map_add]
    change _ + f ((right r - t • left r) z) = _
    rw [k,add_zero]
    exact hv _
  refine ⟨f,v,nf,?_,atv⟩
  intro e
  apply nf
  apply LinearMap.ext
  intro y
  obtain ⟨⟨u,z⟩,rfl⟩ := r.imageJ.mkQ_surjective y
  rw [atv,e,dotProduct_zero,LinearMap.zero_apply]

theorem all_roots (p : r.Covered) (size : 4 < finrank ℂ r.W + finrank ℂ r.G) (t : ℂ) :
    ∃ (f : r.G →ₗ[ℂ] ℂ) (v : V), f ≠ 0 ∧ v ≠ 0 ∧ At r t f v := by
  apply finite_root
  have sub : r.W ≤ LinearMap.ker (right r - t • left r) := by
    intro x hx
    rw [LinearMap.mem_ker,LinearMap.sub_apply,LinearMap.smul_apply,
      show right r x = 0 from right_ker p hx,show left r x = 0 from left_ker p hx,smul_zero,sub_zero]
  have k := (right r - t • left r).finrank_range_add_finrank_ker
  rw [dimV] at k
  have := Submodule.finrank_mono sub
  omega

theorem finite_test {t : ℂ} {f : r.G →ₗ[ℂ] ℂ} {u : V} (a : At r t f u) :
    vecMulVec (r.axis t) u ∈ r.firstPanel := by
  apply (orthMat_iff _ _).mpr
  intro M h
  rw [r.watch_pair a,r.watch_zero h,map_zero]

theorem some_column (m : r.Mirror s) (full : r.H = ⊤) (size : 4 ≤ finrank ℂ r.W + finrank ℂ r.G)
    (pos : 0 < finrank ℂ r.G) : ∃ (z : perp s.y) (u v : V), Column m z u v := by
  rcases low_pencil r.W (left r) (right r) (left_ker m.front.cov) (right_ker m.front.cov)
      pos ((dimV.le).trans size) with h | ⟨t,w,k⟩
  · obtain ⟨f,nf,l⟩ := miss _ h
    obtain ⟨v,hv⟩ := dot_form (f.comp (right r))
    have val (u z : V) : f (r.imageJ.mkQ (u,z)) = z ⬝ᵥ v := by
      rw [show (u,z) = (u,(0 : V)) + ((0 : V),z) by simp,map_add,map_add]
      rw [show f (r.imageJ.mkQ (u,0)) = 0 from l u,zero_add]
      exact hv z
    have nz : v ≠ 0 := by
      intro e
      apply nf
      apply LinearMap.ext
      intro y
      obtain ⟨⟨u,z⟩,rfl⟩ := r.imageJ.mkQ_surjective y
      rw [val,e,dotProduct_zero,LinearMap.zero_apply]
    have mem : vecMulVec r.lastAxis v ∈ r.firstPanel := by
      apply (orthMat_iff _ _).mpr
      intro M h
      rw [r.last_pair val,r.watch_zero h,map_zero]
    let z : perp s.y := ⟨r.lastAxis,by
      change s.y ⬝ᵥ r.lastAxis = 0
      rw [m.sy,last_dot,obsN_x]⟩
    exact ⟨z,v,column_of_test m full r.last_ne nz mem⟩
  have ne : LinearMap.range (right r - t • left r) ≠ ⊤ := by
    intro top
    obtain ⟨x,hx⟩ := LinearMap.range_eq_top.mp top w
    exact k x (sub_eq_iff_eq_add.mp hx)
  have lt := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr ne)
  rw [finrank_top] at lt
  obtain ⟨f,u,_,nu,x⟩ := finite_root lt
  exact ⟨r.across m t,u,column_of_test m full (r.axis_ne t) nu (finite_test x)⟩

end Rank41.Radial.Bnd

#print axioms Rank41.Radial.Bnd.some_column
#print axioms Rank41.Radial.Bnd.all_roots
