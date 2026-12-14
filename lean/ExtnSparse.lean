import ExtnRegular

/-! # Sparse displacements -/

noncomputable section
namespace Rank41.Extn
open Module Matrix Rank41.Incidence Radial Motion Pencil Filter
variable {n : ℕ} (r : Radial n)

def mask (I : Set (Fin n)) : Submodule ℂ (Words n) where
  carrier := {w | ∀ i, i ∉ I → w i = 0}
  zero_mem' _ _ := rfl
  add_mem' {u v} h k i hi := by rw [Pi.add_apply,h _ hi,k _ hi,add_zero]
  smul_mem' c w h i hi := by rw [Pi.smul_apply,h _ hi,smul_zero]

def scope (I : Set (Fin n)) := r.realWords ⊔ (r.simult ⊓ mask I)

def Narrow (b : V) (I : Set (Fin n)) : Prop :=
  ∃ l : Form, ∀ w ∈ r.simult ⊓ mask I, ∀ y, l y = 0 → energy r b w y = 0

def Clear (b : V) (u : Words n) :=
  ∀ I, Narrow r b I → LinearMap.range (diagonal (reads r b) u) ≤ r.thin b ⊔ mask I → False

def Flexible (b : V) := Travels r b r.simult ∧ ∀ I, Travels r b (scope r I)

theorem flexible_general {P : V → Prop} (p : General P) :
    ∃ H, General H ∧ ∀ b, H b → P b ∧ Flexible r b := by
  obtain ⟨W,w,h⟩ := travels_general r p r.simult r.real_sub
  obtain ⟨H,f,k⟩ := enrich_many w (fun I b => Travels r b (scope r I))
    (fun I _ g => travels_general r g _ le_sup_left)
  exact ⟨H,f,fun b hb => ⟨(h b (k b hb).1).1,(h b (k b hb).1).2,(k b hb).2⟩⟩

variable {r} {b : V} {B : r.pairSpace} {I : Set (Fin n)} {l : Form}

def Restricts (r : Radial n) (b : V) (I : Set (Fin n)) (l : Form) :=
  ∀ w ∈ scope r I, ∃ v, ∀ y, l y = 0 → energy r b w y = vecMulVec y.1 v

theorem Narrow.restricts (h : Narrow r b I) (g : r.Covered) :
    ∃ l, Restricts r b I l := by
  obtain ⟨l,e⟩ := h
  refine ⟨l,?_⟩
  intro w hw
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hw
  refine ⟨r.lateral b u,fun y hy => ?_⟩
  rw [map_add,LinearMap.add_apply,e _ hv _ hy,add_zero,energy_row g b hu]; rfl

theorem Restricts.square (h : Restricts r b I l) (a : Good r b)
    (m : B ∈ r.onPlane b) (nB : B ≠ 0) (f : LinearMap.range (r.shot b B) ≤ scope r I) :
    ∃ s : SquareOf (heat r b B), LinearMap.ker s.l = LinearMap.ker l := by
  let A := heat r b B
  have p : Plays a.room A := a.plays m
  let D := LinearMap.ker A
  have kill (x y) (hy : l y = 0) : A x y = 0 := by
    obtain ⟨v,hv⟩ := h _ (f ⟨x,rfl⟩)
    have e : v = 0 := by
      by_contra nv
      have sub : LinearMap.ker A ⊓ LinearMap.ker l ≤ LinearMap.ker head := by
        rintro z ⟨hz,hl⟩
        have t : vecMulVec z.1 v = 0 := (hv z hl).symm.trans
          ((p.swap x z).trans (LinearMap.congr_fun hz x))
        exact (vecMulVec_eq_zero.mp t).resolve_right nv
      have d := Submodule.finrank_mono sub
      have t := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker A) (LinearMap.ker l)
      have w := Submodule.finrank_le (LinearMap.ker A ⊔ LinearMap.ker l : Submodule ℂ T)
      have j := l.finrank_range_add_finrank_ker
      have q := Submodule.finrank_le (LinearMap.range l)
      have k := head.finrank_range_add_finrank_ker
      rw [LinearMap.range_eq_top.mpr (show Function.Surjective head from fun v =>
        ⟨(v,0,0),rfl⟩),finrank_top,dimV,dimT] at k
      rw [dimT] at w j
      rw [finrank_self] at q
      have wide := p.wide
      omega
    exact (hv y hy).trans (by rw [e,vecMulVec_zero])
  have nl : ∃ y, l y ≠ 0 := by
    by_contra! e
    exact a.ne m nB (LinearMap.ext fun x => LinearMap.ext fun y => kill x y (e _))
  obtain ⟨y,ny⟩ := nl
  let x := (l y)⁻¹ • y
  have u : l x = 1 := by rw [show x = _ from rfl,map_smul,smul_eq_mul,inv_mul_cancel₀ ny]
  have e (z t) : A z t = l t • A z x := by
    have d := kill z (t - l t • x) (by rw [map_sub,map_smul,u,smul_eq_mul,mul_one,sub_self])
    rwa [map_sub,map_smul,sub_eq_zero] at d
  have sq (s t) : A s t = l s • l t • A x x := by rw [p.swap,e,p.swap t x,e x]
  have nz : A x x ≠ 0 := by
    intro z
    apply a.ne m nB
    exact LinearMap.ext fun s => LinearMap.ext fun t =>
      (sq s t).trans (by rw [z,smul_zero,smul_zero]; rfl)
  exact ⟨⟨l,x,_,u,nz,sq⟩,rfl⟩

end Rank41.Extn

#print axioms Rank41.Extn.Restricts.square
