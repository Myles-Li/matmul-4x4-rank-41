import ExtnEnergy

/-! # Binary coordinates for a second symmetric response -/

noncomputable section
namespace Rank41.Extn
open Module Matrix Rank41.Incidence Radial Motion Pencil Filter
variable {n : ℕ} (r : Radial n)

variable {R : Room} {A B : Sheet}

structure Companion (s : SquareOf A) (B : Sheet) where
  p : Form
  y : T
  left : s.l y = 0
  right : p s.x = 0
  live : p ≠ 0 → B y ≠ 0 ∧ p y = 1
  eq : ∀ t, B t = s.l t • B s.x + p t • B y

theorem companion (a : Plays R A) (b : Plays R B) (s : SquareOf A) :
    Nonempty (Companion s B) := by
  let L : T →ₗ[ℂ] T := LinearMap.id - s.l.smulRight s.x
  have e (t) : L t = t - s.l t • s.x := rfl
  have zero (t) : s.l (L t) = 0 := by rw [e,map_sub,map_smul,s.unit,smul_eq_mul,mul_one,sub_self]
  have z : L s.x = 0 := by rw [e,s.unit,one_smul,sub_self]
  let G := B.comp L
  have small : rk G ≤ 1 := by
    by_contra! large
    have top : LinearMap.range G ≤ LinearMap.range B := by rintro _ ⟨u,rfl⟩; exact ⟨_,rfl⟩
    have lift : LinearMap.range G = LinearMap.range B :=
      Submodule.eq_of_le_of_finrank_le top (b.small.trans large)
    have two : 2 ≤ rk B := (show 2 ≤ rk G from large).trans (Submodule.finrank_mono top)
    obtain ⟨t,ht⟩ := lift.ge (show B s.x ∈ LinearMap.range B from ⟨_,rfl⟩)
    have h : L t - s.x ∈ LinearMap.ker B := by rw [LinearMap.mem_ker,map_sub]; exact sub_eq_zero.mpr ht
    have k := (s.zero_iff _).mp (b.kernel two a h)
    rw [map_sub,zero,s.unit,sub_eq_zero] at k
    exact zero_ne_one k
  by_cases dead : ∀ t, G t = 0
  · refine ⟨⟨0,0,map_zero _,rfl,fun n => (n rfl).elim,fun t => ?_⟩⟩
    have h : B (L t) = 0 := dead t
    rw [e,map_sub,map_smul,sub_eq_zero] at h
    rw [map_zero,smul_zero,add_zero,h]
  push Not at dead
  obtain ⟨t,nt⟩ := dead
  obtain ⟨l,nl⟩ := Extn.separate nt
  let p : Form := (l (G t))⁻¹ • l.comp G
  have pg (x) : p x = (l (G t))⁻¹ * l (B (L x)) := rfl
  refine ⟨⟨p,L t,zero t,?_,fun _ => ⟨nt,?_⟩,?_⟩⟩
  · rw [pg,z,map_zero,map_zero,mul_zero]
  · rw [pg,e (L t),zero,zero_smul,sub_zero]
    exact inv_mul_cancel₀ nl
  intro x
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp ((same_line G small nt).le ⟨x,rfl⟩)
  have pc : p x = c := by
    change (l (G t))⁻¹ * l (G x) = c
    rw [← hc,map_smul,smul_eq_mul,mul_left_comm,inv_mul_cancel₀ nl,mul_one]
  change c • B (L t) = B (L x) at hc
  rw [pc,hc,e x,map_sub,map_smul,add_sub_cancel]

namespace Companion

variable {s : SquareOf A}

theorem both (p : Companion s B) (b : Plays R B) (x y : T) :
    B x y = s.l x • (s.l y • B s.x s.x + p.p y • B s.x p.y) +
      p.p x • (s.l y • B s.x p.y + p.p y • B p.y p.y) := by
  have u := p.eq x
  rw [u,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.smul_apply]
  have k (w) : B w y = s.l y • B w s.x + p.p y • B w p.y := by
    rw [b.swap,p.eq y,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.smul_apply,
      b.swap s.x w,b.swap p.y w]
  rw [k s.x,k p.y,b.swap p.y s.x]

theorem contracted (p : Companion s B) (b : Plays R B) (Q : Quad) (h : Sym Q) :
    contract Q (fun x y => B x y) =
      s.l (Q s.l) • B s.x s.x + ((2:ℂ) * p.p (Q s.l)) • B s.x p.y +
        p.p (Q p.p) • B p.y p.y := by
  have e (x y) : B x y = s.l x • B s.x y + p.p x • B p.y y :=
    LinearMap.congr_fun (p.eq x) y
  rw [contract_congr e,contract_add,contract_smul Q s.l (B s.x),contract_smul Q p.p (B p.y),
    b.swap s.x (Q s.l),b.swap p.y (Q p.p),e (Q s.l) s.x,e (Q p.p) p.y,b.swap p.y s.x,
    h s.l p.p,two_mul,add_smul]
  abel

theorem hits (p : Companion s B) (b : Plays R B) (v : p.p ≠ 0) :
    B s.x p.y ≠ 0 ∨ B p.y p.y ≠ 0 := by
  by_contra! e
  apply (p.live v).1
  apply LinearMap.ext
  intro x
  rw [b.swap,p.eq x,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.smul_apply,e.1,e.2,
    smul_zero,smul_zero,add_zero]
  rfl

end Companion

theorem SquareOf.contracted (s : SquareOf A) {Q : Quad}
    (z : contract Q (fun x y => A x y) = 0) : s.l (Q s.l) = 0 := by
  rw [contract_congr s.eq] at z
  have z : s.l (Q s.l) • s.C = 0 := (contract_smul Q s.l (s.l.smulRight s.C)).symm.trans z
  exact (smul_eq_zero.mp z).resolve_right s.nonzero

end Rank41.Extn

#print axioms Rank41.Extn.companion
#print axioms Rank41.Extn.Companion.contracted
