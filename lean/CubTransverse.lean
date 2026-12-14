import CubVariation

/-! # A singular line has no transverse first-order chain -/

noncomputable section
namespace Rank41.Cub
open Module Matrix Rank41.Incidence
open CoefficientRankSum RectangularCompletion Restriction Pencil
open scoped Classical

variable {r : Radial 40} {D : Submodule ℂ V} {z t w : perp r.y} {x y : r.E}

theorem At.chain_mem (p : At r D z w x) (c : r.cut z y = r.cut t x) : t.val ∈ D := by
  obtain ⟨a,h,na,_,e,k⟩ := p.anchor
  let s := r.missing z x.val.1
  let M := vecMulVec a h
  let B := vecMulVec z.val x.val.1
  let C := changeColumn (r := r) t z x.val.1 y.val.1
  have hz : h ⬝ᵥ z.val = 0 := e.le (show z.val ∈ ground r.F s from
    (p.section_eq.ge p.path.ends.1).1)
  have mz : M *ᵥ z.val = 0 := by rw [show M = vecMulVec a h from rfl,outer_apply,hz,zero_smul]
  have f : Respects r.F r.X M := by
    intro i hi
    exact k i (fun m => ((r.missing_iff i).mp m).2 ((mem_zeros _ _).mpr hi))
  obtain ⟨N,H,n,d,u,q⟩ := chain_lift p.ctx p.path.nz' p.nx p.cut c
    ((r.allowed_iff _).mpr ⟨mz,f⟩)
  have g : send r.F M B = 0 := by
    funext i
    by_cases hi : i ∈ s
    · exact mul_eq_zero.mpr (Or.inr ((r.missing_iff _).mp hi).1)
    exact mul_eq_zero.mpr (Or.inl (k i hi))
  have hH := p.chain_plane c f n d u g q
  have hh : H ∈ freeInputs r.F s := p.full_block.2.ge
    (fun v => (p.section_eq.ge (hH v)).1)
  have zc : send r.F M C = 0 := by
    funext i
    by_cases hi : i ∈ s
    · have j := congrFun q i
      rw [Pi.add_apply,send_apply,send_apply,hh _ hi,((r.missing_iff _).mp hi).1,
        mul_zero,mul_zero,zero_add] at j
      exact j.symm
    exact mul_eq_zero.mpr (Or.inl (k i hi))
  have mt := recover r.F r.correct M C
  rw [zc,map_zero] at mt
  unfold C at mt
  rw [changeColumn,Matrix.mul_sub,mul_vecMulVec,mul_vecMulVec,
    mz,zero_vecMulVec,sub_zero,eq_comm,vecMulVec_eq_zero] at mt
  have zero := mt.resolve_right (r.first_ne p.path.nz' p.nx p.cut)
  change vecMulVec a h *ᵥ t.val = 0 at zero
  rw [outer_apply] at zero
  exact p.section_eq.le ⟨e.ge ((smul_eq_zero.mp zero).resolve_right na),t.property⟩

def sameRow (r : Radial 40) (z : perp r.y) (i : Fin 40) :=
  ((r.F.right i).comp (rowOuter z.val)).comp r.toFirst

theorem Along.cut_ne (p : Along (r := r) D z w) (h : Context r) {P : r.Projection}
    (o : RegularOn r P D z) : r.cut z ≠ 0 := by
  intro zero
  have high := h.entries
  obtain ⟨x,nx,g⟩ := general_vector (show 0 < finrank ℂ r.E by omega)
    (fun i => LinearMap.ker (sameRow r z i))
  have all (y : r.E) : r.cut z y = 0 := by rw [zero,LinearMap.zero_apply]
  have f := At.make p h o nx (all x)
  have n := vecMulVec_ne_zero p.nz (r.first_ne p.nz' nx (all x))
  obtain ⟨i,hi⟩ := Function.ne_iff.mp
    (show send r.F r.X (vecMulVec z.val x.val.1) ≠ 0 from
      fun t => n (r.xinj (t.trans (map_zero _).symm)))
  have live : r.F.left i r.X ≠ 0 ∧ r.F.right i (vecMulVec z.val x.val.1) ≠ 0 :=
    mul_ne_zero_iff.mp hi
  have low : finrank ℂ ℂ < finrank ℂ r.E := by rw [finrank_self,high]; decide
  obtain ⟨y,iy,ny⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := sameRow r z i) low)
  have j := At.make p h o ny (all y)
  have sub : r.missing z x.val.1 ⊆ r.missing z y.val.1 := by
    intro a ha
    obtain ⟨u,v⟩ := (r.missing_iff _).mp ha
    exact (r.missing_iff _).mpr ⟨show y ∈ LinearMap.ker (sameRow r z a) from
      (g a u).symm ▸ Submodule.mem_top,v⟩
  have l : freeInputs r.F (r.missing z y.val.1) ≤ freeInputs r.F (r.missing z x.val.1) :=
    fun _ m u a => m u (sub a)
  have eq := Submodule.eq_of_le_of_finrank_le l (by
    rw [j.full_block.2,f.full_block.2,columns_dim,columns_dim,f.dim,j.dim])
  have a : vecMulVec z.val x.val.1 ∈ freeInputs r.F (r.missing z x.val.1) :=
    fun b hb => ((r.missing_iff _).mp hb).1
  exact live.2 (eq.ge a i ((r.missing_iff i).mpr ⟨iy,fun m => live.1 (r.silent _ m)⟩))

end Rank41.Cub

#print axioms Rank41.Cub.At.chain_mem
#print axioms Rank41.Cub.Along.cut_ne
