import Successor

/-! # Passing a row along the output relation -/

noncomputable section
namespace Rank41.Radial
open Module Matrix Rank41.Incidence
variable {n : ℕ} (r : Radial n)


abbrev activeSpace := supportedOff r.I
abbrev face (M : Mat4) : Word ℂ (Fin n) := fun i => r.F.left i M

def mixed (a : V) : Word ℂ (Fin n) →ₗ[ℂ] V →ₗ[ℂ] Word ℂ (Fin n) where
  toFun w := LinearMap.pi fun i => w i • (r.F.right i).comp (colOuter a)
  map_add' w v := by
    apply LinearMap.ext
    intro z
    funext i
    exact add_mul (w i) (v i) _
  map_smul' t w := by
    apply LinearMap.ext
    intro z
    funext i
    exact mul_assoc t (w i) _

theorem mixed_apply (a : V) (w : Word ℂ (Fin n)) (z : V) (k : Fin n) :
    r.mixed a w z k = w k * r.F.right k (vecMulVec z a) := rfl

theorem mixed_face (M : Mat4) (z a : V) :
    out r.F (r.mixed a (r.face M) z) = vecMulVec (M *ᵥ z) a :=
  (recover _ r.correct M (vecMulVec z a)).trans (mul_vecMulVec _ _ _)

theorem mixed_scale (a : V) (w : Word ℂ (Fin n)) (z : V) :
    r.mixed a (r.scale r.P w) z = r.scale r.P (r.mixed a w z) := by
  funext k
  simp [mixed_apply,mul_assoc]

theorem scale_kept {w : Word ℂ (Fin n)} (h : w ∈ r.activeSpace) :
    r.scale r.P w ∈ r.activeSpace :=
  (off_iff _ _).mpr fun k hk => by rw [scale_apply,(off_iff _ _).mp h k hk,mul_zero]

theorem mixed_kept {w : Word ℂ (Fin n)} (h : w ∈ r.activeSpace) (a z : V) :
    r.mixed a w z ∈ r.activeSpace :=
  (off_iff _ _).mpr fun k hk => by rw [mixed_apply,(off_iff _ _).mp h k hk,zero_mul]

def Carries (a u : V) (D : Submodule ℂ Mat4) : Prop :=
  ∀ M : Mat4, Respects r.F r.X M → ∃ w ∈ r.activeSpace, ∀ z : V,
    out r.F (r.mixed a w z) - vecMulVec (M *ᵥ z) u ∈ D

theorem face_mem {M : Mat4} (h : Respects r.F r.X M) : r.face M ∈ r.activeSpace :=
  (off_iff _ _).mpr fun k hk => h k (r.silent k hk)

theorem starts (a : V) (D : Submodule ℂ Mat4) : r.Carries a a D := by
  intro M h
  exact ⟨r.face M,r.face_mem h,fun z => by rw [r.mixed_face,sub_self]; exact D.zero_mem⟩

theorem next_error (g : r.Covered) {D : Submodule ℂ Mat4}
    {v u : V} (e : (v,u) ∈ r.E) {w : Word ℂ (Fin n)}
    (f : w ∈ r.activeSpace) {d : V} (m : out r.F w - vecMulVec d v ∈ D) :
    r.decode r.P w - vecMulVec d u ∈ r.advance D := by
  obtain ⟨t,j,a,b⟩ := e d (Or.inr g)
  rw [← b,← map_sub]
  apply r.advance_mem
  · intro k hk
    simp [(off_iff _ _).mp f k hk,j k hk]
  · rwa [map_sub,a]

theorem carry_next (g : r.Covered) {a v u : V} {D : Submodule ℂ Mat4}
    (m : r.Carries a v D) (e : (v,u) ∈ r.E) : r.Carries a u (r.advance D) := by
  intro M h
  obtain ⟨w,f,p⟩ := m M h
  refine ⟨r.scale r.P w,r.scale_kept f,fun z => ?_⟩
  rw [r.mixed_scale]
  exact r.next_error g e (r.mixed_kept f a z) (p z)

theorem carry_mono {D D' : Submodule ℂ Mat4} {a v : V} (c : r.Carries a v D)
    (h : D ≤ D') : r.Carries a v D' := by
  intro M t
  obtain ⟨w,f,p⟩ := c M t
  exact ⟨w,f,fun z => h (p z)⟩

theorem advance_bot : r.advance ⊥ ≤ r.J := by
  rintro _ ⟨w,rfl⟩
  have e : out r.F w.val ∈ (⊥ : Submodule ℂ Mat4) := w.property.2
  rw [Submodule.mem_bot] at e
  exact (r.J_mem _).mpr ⟨w.val,(r.memS _).mpr ⟨e,(off_iff _ _).mp w.property.1⟩,rfl⟩

theorem advance_carry (g : r.Covered) {a v u w : V}
    (e : (a,v) ∈ r.E) (h : (v,u) ∈ r.E) (p : (u,w) ∈ r.E) :
    r.Carries a a r.errors ∧ r.Carries a v r.errors ∧
      r.Carries a u r.errors ∧ r.Carries a w r.errors := by
  have c := r.carry_mono (r.carry_next g (r.starts a ⊥) e) r.advance_bot
  have d := r.carry_next g c h
  exact ⟨r.starts _ _,r.carry_mono c (r.advance_has _),
    r.carry_mono d (r.advance_mono (r.advance_has _)),r.carry_next g d p⟩

end Rank41.Radial

#print axioms Rank41.Radial.next_error
#print axioms Rank41.Radial.advance_carry
