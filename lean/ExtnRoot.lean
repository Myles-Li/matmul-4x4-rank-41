import ExtnRoom

/-! # A square in every pencil of symmetric responses -/

noncomputable section
namespace Rank41.Extn
open Module Matrix Rank41.Incidence Radial Motion Pencil Filter
variable {n : ℕ} (r : Radial n)

namespace Plays

variable {R : Room} {A B : Sheet}

theorem kernel (p : Plays R A) (a : 2 ≤ rk A) (q : Plays R B) :
    LinearMap.ker A ≤ LinearMap.ker B := by
  intro x hx
  apply LinearMap.ext
  intro y
  obtain ⟨w,e⟩ := p.agree a q ⟨y,rfl⟩
  change B x y = 0
  rw [q.swap,← e,p.swap,show A x = 0 from hx]
  rfl

theorem right_split {Y : Type} [AddCommGroup Y] [Module ℂ Y]
    (L : T →ₗ[ℂ] Y) (s : Function.Surjective L) :
    ∃ j : Y →ₗ[ℂ] T, L.comp j = LinearMap.id :=
  LinearMap.exists_rightInverse_of_surjective L (LinearMap.range_eq_top.mpr s)

theorem pencil (p : Plays R A) (a : 2 ≤ rk A) (q : Plays R B) :
    ∃ c : ℂ, rk (B-c • A) ≤ 1 := by
  let X := LinearMap.range A
  have su : Function.Surjective A.rangeRestrict := by
    rintro ⟨_,x,rfl⟩
    exact ⟨x,rfl⟩
  obtain ⟨j,hj⟩ := right_split (Y := X) A.rangeRestrict su
  let G : X →ₗ[ℂ] X := (B.codRestrict X fun x => p.agree a q ⟨x,rfl⟩).comp j
  have pos : 0 < finrank ℂ X := lt_of_lt_of_le (by decide : 0 < 2) a
  obtain h|⟨c,x,nx,hx⟩ := singular_member (A := X) (B := X) (LinearMap.id : X →ₗ[ℂ] X) G pos le_rfl
  · obtain ⟨x,nx,hx⟩ := h
    exact (nx hx).elim
  have e : A (j x) = x.val := congrArg Subtype.val (LinearMap.congr_fun hj x)
  have d : B (j x) = c • x.val := congrArg Subtype.val hx
  have l : LinearMap.ker A ≤ LinearMap.ker (B-c • A) := by
    intro u h
    rw [LinearMap.mem_ker,LinearMap.sub_apply,LinearMap.smul_apply,show A u = 0 from h,
      show B u = 0 from p.kernel a q h,smul_zero,sub_self]
  have lt : LinearMap.ker A < LinearMap.ker (B-c • A) := by
    apply lt_of_le_of_ne l
    intro h
    have m : j x ∈ LinearMap.ker A := by rw [h,LinearMap.mem_ker,LinearMap.sub_apply,
      LinearMap.smul_apply,e,d,sub_self]
    exact nx (Subtype.ext (e.symm.trans m))
  have r (L : Sheet) : rk L + finrank ℂ (LinearMap.ker L) = 6 :=
    (LinearMap.finrank_range_add_finrank_ker (K := ℂ) (V := T) (V₂ := Channel) L).trans dimT
  have t := r A
  have u := r (B-c • A)
  have b := Submodule.finrank_lt_finrank_of_lt lt
  have s := p.small
  exact ⟨c,by omega⟩

end Plays

structure SquareOf (A : Sheet) where
  l : Form
  x : T
  C : Mat4
  unit : l x = 1
  nonzero : C ≠ 0
  eq : ∀ y z : T, A y z = l y • l z • C

variable {R : Room} {A B : Sheet}

theorem get_square (p : Plays R A) (s : rk A ≤ 1) (n : A ≠ 0) : Nonempty (SquareOf A) := by
  obtain ⟨x,nx⟩ : ∃ x, A x ≠ 0 := by by_contra! z; exact n (LinearMap.ext z)
  obtain ⟨h,nh⟩ := Extn.separate nx
  let l := (h (A x))⁻¹ • h.comp A
  have e : l x = 1 := inv_mul_cancel₀ nh
  have d (y : T) : A y = l y • A x := by
    obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp ((same_line A s nx).le ⟨y,rfl⟩)
    change A y = ((h (A x))⁻¹ * h (A y)) • A x
    rw [← ht,map_smul,smul_eq_mul,mul_left_comm,inv_mul_cancel₀ nh,mul_one]
  have k (y z) : A y z = l y • l z • A x x := by
    rw [d y,LinearMap.smul_apply,p.swap,d z]
    rfl
  have nz : A x x ≠ 0 := by
    intro h
    exact nx (LinearMap.ext fun y => by rw [k x y,h,smul_zero,smul_zero]; rfl)
  exact ⟨⟨l,x,A x x,e,nz,k⟩⟩

theorem SquareOf.zero_iff (s : SquareOf A) (y : T) : A y = 0 ↔ s.l y = 0 := by
  constructor
  · intro h
    have v := s.eq y s.x
    rw [h,LinearMap.zero_apply,s.unit,one_smul,eq_comm,smul_eq_zero] at v
    exact v.resolve_right s.nonzero
  intro h
  exact LinearMap.ext fun z => by rw [s.eq,h,zero_smul]; rfl

theorem find_square {X : Type} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    (L : X →ₗ[ℂ] Sheet) (p : ∀ x, Plays R (L x))
    (inj : ∀ x, L x = 0 → x = 0) (d : 2 ≤ finrank ℂ X) :
    ∃ x, x ≠ 0 ∧ Nonempty (SquareOf (L x)) := by
  have : Nontrivial X := finrank_pos_iff.mp (by omega : 0 < finrank ℂ X)
  obtain ⟨x,nx⟩ := exists_ne (0 : X)
  by_cases s : rk (L x) ≤ 1
  · exact ⟨x,nx,get_square (p x) s (mt (inj x) nx)⟩
  obtain ⟨y,hy⟩ := second (x := x) d
  obtain ⟨c,hc⟩ := (p x).pencil (by omega) (p y)
  have nz : y - c • x ≠ 0 := fun h => hy (Submodule.mem_span_singleton.mpr
    ⟨c,(sub_eq_zero.mp h).symm⟩)
  exact ⟨_,nz,get_square (p _) (by rw [map_sub,map_smul]; exact hc) (mt (inj _) nz)⟩

end Rank41.Extn

#print axioms Rank41.Extn.find_square
