import ExtnNoise
import PencilGrowth

/-! # Two and three independent matches -/

noncomputable section
namespace Rank41.Extn
open Module Matrix Rank41.Incidence Radial Motion Pencil Filter
variable {n : ℕ} (r : Radial n)

variable {X Z : Type} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    [AddCommGroup Z] [Module ℂ Z]

abbrev line {Y : Type} [AddCommGroup Y] [Module ℂ Y] (x : Y) := Submodule.span ℂ {x}

omit [FiniteDimensional ℂ X] in
theorem line_le (x : X) : finrank ℂ (line x) ≤ 1 := by
  simpa [line] using finrank_span_le_card (R := ℂ) ({x} : Set X)

theorem second {x : X} (d : 2 ≤ finrank ℂ X) : ∃ y, y ∉ line x := by
  have h := line_le x
  obtain ⟨y,hy⟩ := (line x).exists_of_finrank_lt (by omega)
  exact ⟨y,by simpa using hy 1 one_ne_zero⟩

theorem alternating_three [FiniteDimensional ℂ Z] (d : 3 ≤ finrank ℂ X)
    (A : X →ₗ[ℂ] X →ₗ[ℂ] Z) (z : ∀ x, A x x = 0)
    (ne : ∀ x, x ≠ 0 → ∀ y, A x y = 0 → y ∈ line x)
    (S : Submodule ℂ Z) (k : ∀ x y, A x y ∈ S) :
    3 ≤ finrank ℂ S := by
  have : Nontrivial X := finrank_pos_iff.mp (by omega : 0 < finrank ℂ X)
  obtain ⟨x,nx⟩ := exists_ne (0 : X)
  obtain ⟨y,ny⟩ := second (x := x) (by omega)
  let D := line x ⊔ line y
  have ld : finrank ℂ D ≤ 2 :=
    ((line x).finrank_add_le_finrank_add_finrank (line y)).trans
      (Nat.add_le_add (line_le x) (line_le y))
  obtain ⟨w,hw⟩ := D.exists_of_finrank_lt (by omega)
  by_contra! small
  have eq : line (A x y) ⊔ line (A x w) = S := by
    have l : line (A x y) ⊔ line (A x w) ≤ S := sup_le
      ((Submodule.span_singleton_le_iff_mem _ _).mpr (k x y))
      ((Submodule.span_singleton_le_iff_mem _ _).mpr (k x w))
    have h : line (A x y) < line (A x y) ⊔ line (A x w) := by
      apply lt_of_le_of_ne le_sup_left
      intro e
      obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp
        ((sup_eq_left.mp e.symm) (Submodule.mem_span_singleton_self _))
      have p := ne x nx (w - c • y) (by rw [map_sub,map_smul,hc,sub_self])
      apply hw 1 one_ne_zero
      have q : (w-c • y) + c • y ∈ D :=
        Submodule.add_mem_sup p (Submodule.mem_span_singleton.mpr ⟨c,rfl⟩)
      rwa [one_smul,← sub_add_cancel (w) (c • y)]
    have u := Submodule.finrank_lt_finrank_of_lt h
    rw [show finrank ℂ (line (A x y)) = 1 from finrank_span_singleton
      (fun t => ny (ne x nx y t))] at u
    exact Submodule.eq_of_le_of_finrank_le l (by omega)
  obtain ⟨_,hu,_,hv,e⟩ := Submodule.mem_sup.mp (eq.ge (k y w))
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hu
  obtain ⟨b,rfl⟩ := Submodule.mem_span_singleton.mp hv
  have rev : A y x = -(A x y) := by
    have t := z (y+x)
    simp only [map_add,LinearMap.add_apply,z,zero_add,add_zero] at t
    exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans t)
  have a0 : A (y-b • x) (w+a • x) = 0 := by
    rw [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,map_add,map_smul,
      map_add,map_smul,z,smul_zero,add_zero,rev,smul_neg,← e]
    abel
  have nz : y-b • x ≠ 0 := fun t => ny
    (Submodule.mem_span_singleton.mpr ⟨b,(sub_eq_zero.mp t).symm⟩)
  have l : y-b • x ∈ D :=
    D.sub_mem (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
      (Submodule.mem_sup_left (Submodule.mem_span_singleton.mpr ⟨_,rfl⟩))
  have l' : w+a • x ∈ D := ((Submodule.span_singleton_le_iff_mem _ _).mpr l) (ne _ nz _ a0)
  apply hw 1 one_ne_zero
  rw [one_smul]
  exact (D.add_mem_iff_left (Submodule.mem_sup_left (Submodule.mem_span_singleton.mpr
    ⟨_,rfl⟩))).mp l'

abbrev Wave := V →ₗ[ℂ] T

def pair (x y : T) : Wave :=
  (dotLeft x.1).smulRight y + (dotLeft y.1).smulRight x

theorem pair_apply (x y : T) (a : V) :
    pair x y a = (x.1 ⬝ᵥ a) • y + (y.1 ⬝ᵥ a) • x := rfl

def bracket (P Q : X →ₗ[ℂ] T) : X →ₗ[ℂ] X →ₗ[ℂ] Wave where
  toFun x :=
    { toFun := fun y => pair (P x) (Q y) - pair (P y) (Q x)
      map_add' y z := by
        apply LinearMap.ext
        intro a
        simp only [map_add,LinearMap.sub_apply,LinearMap.add_apply,pair_apply,Prod.fst_add,
          add_dotProduct,smul_add,add_smul]
        abel
      map_smul' c y := by
        apply LinearMap.ext
        intro a
        simp only [map_smul,LinearMap.sub_apply,LinearMap.smul_apply,pair_apply,Prod.smul_fst,
          RingHom.id_apply,smul_dotProduct,smul_sub,smul_add,smul_assoc,smul_comm c] }
  map_add' x z := by
    apply LinearMap.ext
    intro y
    apply LinearMap.ext
    intro a
    simp only [LinearMap.coe_mk,AddHom.coe_mk,map_add,LinearMap.sub_apply,LinearMap.add_apply,pair_apply,Prod.fst_add,
      add_dotProduct,smul_add,add_smul]
    abel
  map_smul' c x := by
    apply LinearMap.ext
    intro y
    apply LinearMap.ext
    intro a
    simp only [LinearMap.coe_mk,AddHom.coe_mk,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,pair_apply,Prod.smul_fst,
      RingHom.id_apply,smul_dotProduct,smul_sub,smul_add,smul_assoc,smul_comm c]

omit [FiniteDimensional ℂ X] in
theorem bracket_apply (P Q : X →ₗ[ℂ] T) (x y : X) :
    bracket P Q x y = pair (P x) (Q y) - pair (P y) (Q x) := rfl

def Symmetric (M : Wave) := ∀ a b, (M a).1 ⬝ᵥ b = (M b).1 ⬝ᵥ a

omit [FiniteDimensional ℂ X] in
theorem symmetric_bracket (P Q : X →ₗ[ℂ] T) (x y : X) :
    Symmetric (bracket P Q x y) := by
  intro a b
  simp only [bracket_apply,LinearMap.sub_apply,pair_apply,Prod.fst_sub,Prod.fst_add,
    Prod.smul_fst,sub_dotProduct,add_dotProduct,smul_dotProduct,smul_eq_mul]
  ring

omit [FiniteDimensional ℂ X] in
theorem bracket_ne (P Q : X →ₗ[ℂ] T) (ip : Function.Injective P)
    (ne : ∀ x, x ≠ 0 → ∀ c : ℂ, Q x ≠ c • P x)
    (x : X) (nx : x ≠ 0) (y : X) (z : bracket P Q x y = 0) : y ∈ line x := by
  by_contra ny
  let S := line x ⊔ line y
  have d : 2 ≤ finrank ℂ S := by
    have t : line x < S := lt_of_le_of_ne le_sup_left (fun e => ny
      ((sup_eq_left.mp e.symm) (Submodule.mem_span_singleton_self _)))
    have h := Submodule.finrank_lt_finrank_of_lt t
    rw [show finrank ℂ (line x) = 1 from finrank_span_singleton nx] at h
    exact h
  apply quadratic d (P.domRestrict S) (Q.domRestrict S) (fun _ _ e => Subtype.ext (ip e))
    (fun u nu => ne u.val (fun e => nu (Subtype.ext e)))
  intro i u v
  have c (a b : S) : bracket P Q a.val b.val = 0 := by
    have rev : bracket P Q y x = 0 := by
      rw [bracket_apply] at z
      rw [bracket_apply,sub_eq_zero,sub_eq_zero.mp z]
    have ex (a : S) : ∃ r t : ℂ, a.val = r • x + t • y := by
      obtain ⟨_,h,_,k,p⟩ := Submodule.mem_sup.mp a.property
      obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp h
      obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp k
      exact ⟨r,t,p.symm⟩
    obtain ⟨s,t,a₀⟩ := ex a
    obtain ⟨k,l,b₀⟩ := ex b
    rw [a₀,b₀]
    have zero (w) : bracket P Q w w = 0 := sub_self _
    simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,zero,z,rev,
      smul_zero,add_zero]
  have e := LinearMap.congr_fun (c u v) (Pi.single i 1)
  rw [bracket_apply,LinearMap.sub_apply,LinearMap.zero_apply,sub_eq_zero,pair_apply,pair_apply] at e
  simp only [dotProduct_single,mul_one] at e
  exact e

theorem three_brackets (P Q : X →ₗ[ℂ] T) (d : 3 ≤ finrank ℂ X)
    (ip : Function.Injective P) (ne : ∀ x, x ≠ 0 → ∀ c : ℂ, Q x ≠ c • P x)
    (S : Submodule ℂ Wave) (h : ∀ x y, bracket P Q x y ∈ S) : 3 ≤ finrank ℂ S :=
  alternating_three d (bracket P Q) (fun _ => sub_self _) (bracket_ne P Q ip ne) S h

end Rank41.Extn

#print axioms Rank41.Extn.three_brackets
