import OneSide

/-! # No residual bilinear equation on a doubly regular pencil -/

noncomputable section
namespace Rank41.Pencil
open Module Matrix Rank41.Incidence

open CoefficientRankSum RectangularCompletion


theorem avoid_three {X : Type} [AddCommGroup X] [Module ℂ X]
    (P Q T : Submodule ℂ X) (hp : P ≠ ⊤) (hq : Q ≠ ⊤) (ht : T ≠ ⊤) :
    ∃ x : X, x ∉ P ∧ x ∉ Q ∧ x ∉ T := by
  let H : Option Bool → Submodule ℂ X
    | none => P
    | some true => Q
    | some false => T
  have n : ∀ i, H i ≠ ⊤ := by
    rintro (_|(_|_))
    exact hp
    exact ht
    exact hq
  obtain ⟨x,hx⟩ := Submodule.exists_forall_notMem_of_forall_ne_top H n
  exact ⟨x,hx none,hx (some true),hx (some false)⟩

variable {A N C : LabelRead} {x y : V}

theorem outside_ray (hi : 3 ≤ (entries A).rank) (x y : V) :
    ∃ b, A (vecMulVec x b) = 0 ∧ entries A *ᵥ b ∉ ray (entries A *ᵥ y) := by
  by_contra! all
  let f := evalRow A x
  let g := (entries A).mulVecLin
  have a : rk f ≤ 1 := (Submodule.finrank_le _).trans (finrank_self ℂ).le
  have b : LinearMap.range (g.domRestrict (LinearMap.ker f)) ≤ ray (entries A *ᵥ y) := by
    rintro _ ⟨w,rfl⟩
    exact all w.val w.property
  have t : (entries A).rank ≤ 1+1 := (rk_restrict f g).trans
    (Nat.add_le_add a ((Submodule.finrank_mono b).trans (dim_ray _)))
  exact Nat.not_le_of_lt hi t

theorem Residual.hyperplane (r : Residual A N C x y) (p : Chart A N x y)
    (hi : 3 ≤ (entries A).rank) (w b : V) (hb : A (vecMulVec x b) = 0) :
    C (vecMulVec w b) = 0 := by
  by_contra bad
  let K := LinearMap.ker (evalRow A x)
  let H := LinearMap.ker ((evalRow C w).domRestrict K)
  let G := LinearMap.ker ((evalRow N x).domRestrict K)
  let S := (ray (entries A *ᵥ y)).comap ((entries A).mulVecLin.domRestrict K)
  have h : H ≠ ⊤ := by
    intro t
    exact bad (show (⟨b,hb⟩ : K) ∈ H by rw [t]; exact Submodule.mem_top)
  obtain ⟨u,v,d⟩ := p.row
  have g : G ≠ ⊤ := by
    intro t
    exact (d.ne.trans_ne one_ne_zero)
      (show (⟨v,d.ae⟩ : K) ∈ G by rw [t]; exact Submodule.mem_top)
  have s : S ≠ ⊤ := by
    obtain ⟨c,hc,nc⟩ := outside_ray hi x y
    intro t
    exact nc (show (⟨c,hc⟩ : K) ∈ S by rw [t]; exact Submodule.mem_top)
  obtain ⟨c,ch,cg,cs⟩ := avoid_three H G S h g s
  exact cs (r.parallel p (b := c.val) c.property cg (u := w) ch)

theorem Full.flip {f g : Form} (r : Full f g) : Full g f := by
  obtain ⟨u,v,t⟩ := r
  exact ⟨v,u,t.ne,t.ae,t.nd,t.ad⟩

theorem Residual.flip (r : Residual A N C x y) : Residual N A C x y := by
  refine ⟨r.col,r.row,?_⟩
  intro b
  filter_upwards [r.along b] with t h using fun w hw ha => h w ha hw

theorem Residual.zero (r : Residual A N C x y) (p : Chart A N x y)
    (ha : 3 ≤ (entries A).rank) (hn : 3 ≤ (entries N).rank) : C = 0 := by
  obtain ⟨d,e,s⟩ := p.row
  have q : Chart N A x y := ⟨p.nx,p.ax,p.col.flip,p.row.flip⟩
  have z (w b : V) : C (vecMulVec w b) = 0 := by
    let f := evalRow A x
    have t : f (b - f b • d) = 0 := by
      rw [map_sub,map_smul,show f d = 1 from s.ad,smul_eq_mul,mul_one,sub_self]
    have v : evalRow C w (b - f b • d) = 0 := r.hyperplane p ha w _ t
    rw [map_sub,map_smul,evalRow_apply,evalRow_apply,evalRow_apply,r.flip.hyperplane q hn w d s.nd,
      smul_zero,sub_zero] at v
    exact v
  apply entries_inj
  rw [map_zero]
  ext i j
  change C (Matrix.single i j 1) = 0
  rw [← unit_outer,z]

end Rank41.Pencil

#print axioms Rank41.Pencil.Residual.zero
