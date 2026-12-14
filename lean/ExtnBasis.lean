import ExtnCompanion

/-! # Two response channels together with the physical rows -/

noncomputable section
namespace Rank41.Extn
open Module Matrix Rank41.Incidence Radial Motion Pencil Filter
variable {n : ℕ} (r : Radial n)

variable {R : Room} {A B : Sheet} {s : SquareOf A}

def joint (l m : Form) := LinearMap.ker (l.prod m)

theorem joint_dim (l m : Form) : 4 ≤ finrank ℂ (joint l m) := by
  have e := (l.prod m).finrank_range_add_finrank_ker
  have t := Submodule.finrank_le (LinearMap.range (l.prod m))
  rw [finrank_prod,finrank_self] at t
  rw [dimT] at e
  unfold joint
  omega

theorem joint_left {l m : Form} {x : T} (h : x ∈ joint l m) : l x = 0 :=
  congrArg Prod.fst (LinearMap.mem_ker.mp h)

theorem joint_right {l m : Form} {x : T} (h : x ∈ joint l m) : m x = 0 :=
  congrArg Prod.snd (LinearMap.mem_ker.mp h)

theorem SquareOf.unit_ne (s : SquareOf A) : A s.x ≠ 0 :=
  fun e => one_ne_zero (s.unit.symm.trans ((s.zero_iff _).mp e))

theorem SquareOf.outside (s : SquareOf A) (b : Plays R B) (n : B ∉ line A) :
    ∃ z, B z ∉ line (A s.x) := by
  by_contra! m
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (m s.x)
  apply n
  apply Submodule.mem_span_singleton.mpr
  refine ⟨c,?_⟩
  apply LinearMap.ext
  intro y
  obtain ⟨k,hk⟩ := Submodule.mem_span_singleton.mp (m y)
  have e : c * s.l y = k := by
    have t := b.swap s.x y
    rw [← hc,← hk,LinearMap.smul_apply,LinearMap.smul_apply,s.eq,s.eq,s.unit,
      one_smul,one_smul,one_smul,smul_smul,← sub_eq_zero,← sub_smul] at t
    exact sub_eq_zero.mp ((smul_eq_zero.mp t).resolve_right s.nonzero)
  rw [LinearMap.smul_apply,← hk,← e,mul_smul]
  apply LinearMap.ext
  intro u
  simp only [LinearMap.smul_apply,s.eq,s.unit,one_smul]

def channelMap (R : Room) (F G : Channel) : T →ₗ[ℂ] Channel :=
  R.row.coprod (((LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight F).coprod
    ((LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight G))

theorem channels (R : Room) (F G : Channel) (x : T) :
    channelMap R F G x = R.row x.1 + (x.2.1 • F + x.2.2 • G) := rfl

theorem channel_inj (k : Companion s B) (b : Plays R B) {z : T} (ne : B z ∉ line (A s.x)) :
    Function.Injective (channelMap R (A s.x) (B z)) := by
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨v,c,d⟩ h
  change R.row v + (c • A s.x + d • B z) = 0 at h
  have vz : v = 0 := by
    by_contra n
    apply Nat.not_le_of_lt (joint_dim s.l k.p)
    apply R.narrow _ (a := 0)
    intro y hy
    apply column_ray (v := 0) _ n
    have s0 : A s.x y = 0 := by rw [s.eq,joint_left hy,zero_smul,smul_zero]
    have b0 : B z y = 0 := by
      rw [b.swap,k.eq,joint_left hy,joint_right hy,zero_smul,zero_smul,add_zero]
      rfl
    have t := LinearMap.congr_fun h y
    rw [LinearMap.add_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.smul_apply,
      s0,b0,smul_zero,smul_zero,add_zero,add_zero] at t
    exact t.trans (vecMulVec_zero 0).symm
  rw [vz,map_zero,zero_add] at h
  have zd : d = 0 := by
    by_contra nd
    apply ne
    apply Submodule.mem_span_singleton.mpr
    refine ⟨d⁻¹ * (-c),?_⟩
    rw [mul_smul,neg_smul,← eq_neg_of_add_eq_zero_right h,inv_smul_smul₀ nd]
  rw [zd,zero_smul,add_zero] at h
  exact Prod.ext vz (Prod.ext ((smul_eq_zero.mp h).resolve_right s.unit_ne) zd)

theorem Companion.room (p : Companion s B) (a : Plays R A) (b : Plays R B)
    (n : B ∉ line A) :
    ∃ z, ∀ J : Sheet, LinearMap.range J ≤ R.K →
      ∃ (v : T →ₗ[ℂ] V) (f g : Form), ∀ x, J x = R.row (v x) + (f x • A s.x + g x • B z) := by
  obtain ⟨z,nz⟩ := s.outside b n
  let L := channelMap R (A s.x) (B z)
  have i : Function.Injective L := channel_inj p b nz
  have eq : LinearMap.range L = R.K := by
    apply Submodule.eq_of_le_of_finrank_le
    · rintro _ ⟨x,rfl⟩
      exact R.K.add_mem (R.physical ⟨_,rfl⟩)
        (R.K.add_mem (R.K.smul_mem _ (a.inside ⟨_,rfl⟩)) (R.K.smul_mem _ (b.inside ⟨_,rfl⟩)))
    rw [LinearMap.finrank_range_of_inj i,dimT]
    exact R.size
  obtain ⟨P,hP⟩ := L.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr i)
  refine ⟨z,fun J sub => ⟨head.comp (P.comp J),side.comp (P.comp J),cross.comp (P.comp J),?_⟩⟩
  intro x
  change J x = L (P (J x))
  obtain ⟨y,hy⟩ := eq.ge (sub ⟨x,rfl⟩)
  rw [← hy,show P (L y) = y from LinearMap.congr_fun hP y]

end Rank41.Extn

#print axioms Rank41.Extn.Companion.room
