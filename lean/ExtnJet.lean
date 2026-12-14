import ExtnBalanced

/-! # First-order motion of an extra coefficient

A linearization with one auxiliary variable allows a zero extra coefficient
to be kept zero to first order at a general normal.
-/

noncomputable section
namespace Rank41.Extn
open Module Matrix Rank41.Incidence Radial Motion Pencil Filter
variable {n : ℕ} (r : Radial n)

abbrev Data (n : ℕ) := T →ₗ[ℂ] Words n

def surfaceWord (b : V) (B : r.pairSpace) : Data n :=
  ((pack r.F B.val).comp (r.surface b)).comp head

theorem surfaceWord_eq (b : V) (B : r.pairSpace) (x : T) :
    surfaceWord r b B x = send r.F (r.surface b x.1) B.val := rfl

def samples : V →ₗ[ℂ] r.pairSpace →ₗ[ℂ] Data n where
  toFun b :=
    { toFun := surfaceWord r b
      map_add' B C := LinearMap.ext fun x =>
        (send r.F (r.surface b x.1)).map_add B.val C.val
      map_smul' t B := LinearMap.ext fun x =>
        (send r.F (r.surface b x.1)).map_smul t B.val }
  map_add' b c := by
    apply LinearMap.ext
    intro B
    apply LinearMap.ext
    intro x
    change send r.F (r.surface (b+c) x.1) B.val = send r.F (r.surface b x.1) B.val +
      send r.F (r.surface c x.1) B.val
    rw [surface_apply,vecMulVec_add,map_add,send_add]
    rfl
  map_smul' t b := by
    apply LinearMap.ext
    intro B
    apply LinearMap.ext
    intro x
    change send r.F (r.surface (t • b) x.1) B.val = t • send r.F (r.surface b x.1) B.val
    rw [surface_apply,vecMulVec_smul,map_smul,send_smul]
    rfl

theorem samples_real (b : V) (B : r.pairSpace) (x : T) :
    r.shot b B x - samples r b B x ∈ r.realWords := by
  change r.shot b B x - send r.F (r.surface b x.1) B.val ∈ r.realWords
  apply (Submodule.Quotient.mk_eq_zero _).mp
  change r.realWords.mkQ (_-_) = 0
  rw [map_sub,r.shot_family,r.family_apply,sub_self]

def variation (b c : V) (B C : r.pairSpace) : Data n := r.shot b C + samples r c B

variable {r} {b c : V} {B C : r.pairSpace}

namespace Single

def silent (s : Single r) (b : V) (B : r.pairSpace) :=
  ∀ x, s.β b (r.shot b B x) = 0

def derivative (s : Single r) (b c : V) (B C : r.pairSpace) : Form :=
  (s.β b).comp (variation r b c B C) + (s.β c).comp (r.shot b B)

structure Jet (s : Single r) (b c : V) (B C : r.pairSpace) : Prop where
  support : ∀ i, r.F.right i B.val = 0 → r.F.right i C.val = 0
  inSpace : ∀ x, variation r b c B C x ∈ r.simult
  quiet : s.silent b B → s.derivative b c B C = 0

def Flows (s : Single r) (b : V) :=
  ∀ B ∈ r.onPlane b, ∀ c, ∃ C, s.Jet b c B C

theorem β_samples (s : Single r) (d a : V) (B : r.pairSpace) (x : T) :
    s.β d (r.shot a B x) = s.β d (samples r a B x) := by
  have h := s.off d _ (samples_real r a B x)
  rwa [map_sub,sub_eq_zero] at h

abbrev Joint (r : Radial n) := r.pairSpace × Data n
abbrev codomain (r : Radial n) := (T →ₗ[ℂ] (Words n ⧸ r.simult)) × Data n × Form

def liftAt (s : Single r) (l : V →ₗ[ℂ] ℂ) (b : V) : Joint r →ₗ[ℂ] codomain r :=
  let p := LinearMap.fst ℂ r.pairSpace (Data n)
  let q := LinearMap.snd ℂ r.pairSpace (Data n)
  let H := (samples r b).comp p
  ((LinearMap.compRight ℂ r.simult.mkQ).comp H).prod
    ((H - l b • q).prod ((LinearMap.compRight ℂ (s.β b)).comp q))

def lifted (s : Single r) (l : V →ₗ[ℂ] ℂ) : V →ₗ[ℂ] Joint r →ₗ[ℂ] codomain r where
  toFun := s.liftAt l
  map_add' b c := by
    apply LinearMap.ext
    intro x
    apply Prod.ext
    · apply LinearMap.ext
      intro t
      change r.simult.mkQ (samples r (b+c) x.1 t) =
        r.simult.mkQ (samples r b x.1 t) + r.simult.mkQ (samples r c x.1 t)
      rw [map_add,LinearMap.add_apply,LinearMap.add_apply,map_add]
    apply Prod.ext
    · change samples r (b+c) x.1 - l (b+c) • x.2 =
        samples r b x.1 - l b • x.2 + (samples r c x.1 - l c • x.2)
      rw [map_add,map_add,LinearMap.add_apply,add_smul]
      abel
    · change (s.β (b+c)).comp x.2 = (s.β b).comp x.2 + (s.β c).comp x.2
      rw [map_add]; rfl
  map_smul' t b := by
    apply LinearMap.ext
    intro x
    apply Prod.ext
    · apply LinearMap.ext
      intro v
      change r.simult.mkQ (samples r (t • b) x.1 v) = t • r.simult.mkQ (samples r b x.1 v)
      rw [map_smul,LinearMap.smul_apply,LinearMap.smul_apply,map_smul]
    apply Prod.ext
    · change samples r (t • b) x.1 - l (t • b) • x.2 =
        t • (samples r b x.1 - l b • x.2)
      rw [map_smul,map_smul,LinearMap.smul_apply,smul_assoc,smul_sub]
    · change (s.β (t • b)).comp x.2 = t • (s.β b).comp x.2
      rw [map_smul]; rfl

def test (r : Radial n) := (LinearMap.compRight ℂ
  (LinearMap.compRight (M := T) ℂ r.simult.mkQ)).comp (samples r)

theorem tested (g : r.Covered) (e : B ∈ r.onPlane b) : test r b B = 0 := by
  apply LinearMap.ext
  intro t
  have k := r.shot_simult g e (show r.shot b B t ∈ LinearMap.range (r.shot b B) from ⟨_,rfl⟩)
  have a := r.simult.sub_mem k (r.real_sub (samples_real r b B t))
  rw [sub_sub_cancel] at a
  exact (Submodule.Quotient.mk_eq_zero r.simult).mpr a

theorem test_variation (h : test r b C + test r c B = 0) (x : T) :
    variation r b c B C x ∈ r.simult := by
  have q : samples r b C x + samples r c B x ∈ r.simult := by
    apply (Submodule.Quotient.mk_eq_zero _).mp
    change r.simult.mkQ (_+_) = 0
    rw [map_add]
    exact LinearMap.congr_fun h x
  have d := r.simult.add_mem (r.real_sub (samples_real r b C x)) q
  rw [← add_assoc,sub_add_cancel] at d
  exact d

theorem lifted_zero (s : Single r) (g : r.Covered) (e : B ∈ r.onPlane b)
    (z : s.silent b B) {l : V →ₗ[ℂ] ℂ} (h : l b ≠ 0) :
    s.lifted l b (B,(l b)⁻¹ • samples r b B) = 0 := by
  refine Prod.ext (tested g e) (Prod.ext ?_ ?_)
  · change samples r b B - l b • (l b)⁻¹ • samples r b B = 0
    rw [smul_inv_smul₀ h,sub_self]
  · change (s.β b).comp ((l b)⁻¹ • samples r b B) = 0
    apply LinearMap.ext
    intro t
    rw [LinearMap.comp_apply,LinearMap.smul_apply,map_smul,← s.β_samples,z,smul_zero]
    rfl

theorem lift_derivative (s : Single r) (l : V →ₗ[ℂ] ℂ)
    {Z W : Data n} (f : s.lifted l b (B,Z) = 0)
    (v : s.lifted l b (C,W) + s.lifted l c (B,Z) = 0) :
    s.derivative b c B C = 0 := by
  have bz : samples r b B = l b • Z :=
    sub_eq_zero.mp (congrArg (fun x : codomain r => x.2.1) f)
  have q : (samples r b C - l b • W) + (samples r c B - l c • Z) = 0 :=
    congrArg (fun x : codomain r => x.2.1) v
  have k : samples r b C + samples r c B = l b • W + l c • Z := by
    apply sub_eq_zero.mp
    rw [← q]
    abel
  apply LinearMap.ext
  intro t
  have z : s.β b (Z t) = 0 := LinearMap.congr_fun
    (show (s.β b).comp Z = 0 from congrArg (fun x : codomain r => x.2.2) f) t
  have m : s.β b (W t) + s.β c (Z t) = 0 := LinearMap.congr_fun
    (show (s.β b).comp W + (s.β c).comp Z = 0 from
      congrArg (fun x : codomain r => x.2.2) v) t
  change s.β b (r.shot b C t + samples r c B t) + s.β c (r.shot b B t) = 0
  rw [map_add,s.β_samples,s.β_samples,← map_add,← LinearMap.add_apply,k,bz,
    LinearMap.add_apply,LinearMap.smul_apply,LinearMap.smul_apply,LinearMap.smul_apply,
    map_add,map_smul,map_smul,map_smul,z,smul_zero,add_zero,← smul_add,m,smul_zero]

theorem selected {X Y : Type} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    [AddCommGroup Y] [Module ℂ Y] {P : V → Prop} (p : General P)
    (L : V →ₗ[ℂ] X →ₗ[ℂ] Y) (D : X →ₗ[ℂ] r.pairSpace) :
    ∃ H : V → Prop, General H ∧ ∀ b, H b → P b ∧
      ∀ x, L b x = 0 → ∀ c, ∃ y,
        (∀ k, r.F.right k (D x).val = 0 → r.F.right k (D y).val = 0) ∧
        L b y + L c x = 0 := by
  obtain ⟨H,h,k⟩ := peak_general p L (fun s => (r.supported s).comap D)
  refine ⟨H,h,fun b hb => ⟨(k b hb).1,?_⟩⟩
  intro x e c
  obtain ⟨y,hy,u⟩ := (k b hb).2 (dark r.F (D x).val) x (fun _ a => a) e c
  refine ⟨-y,?_,by rw [map_neg,u,neg_add_cancel]⟩
  intro i hi
  rw [map_neg,Submodule.coe_neg,map_neg,show r.F.right i (D y).val = 0 from hy i hi,neg_zero]

theorem flows_general (s : Single r) (g : r.Covered) {P : V → Prop} (p : General P) :
    ∃ H : V → Prop, General H ∧ ∀ b, H b → P b ∧ s.Flows b := by
  obtain ⟨l,nl⟩ := Extn.separate r.g.toFrame.right_ne
  have a : LinearMap.ker l ≠ ⊤ := fun h =>
    nl (show r.y ∈ LinearMap.ker l by rw [h]; trivial)
  obtain ⟨W,w,k⟩ := selected (r := r) (p.avoid (fun _ : Unit => LinearMap.ker l)
    (fun _ => a)) (test r) LinearMap.id
  obtain ⟨H,h,q⟩ := selected (r := r) w (s.lifted l) (LinearMap.fst ℂ r.pairSpace (Data n))
  refine ⟨H,h,?_⟩
  intro b hb
  obtain ⟨j,f⟩ := q b hb
  obtain ⟨⟨pb,lb⟩,m⟩ := k b j
  refine ⟨pb,?_⟩
  intro B hB c
  by_cases sil : s.silent b B
  · have l0 := s.lifted_zero g hB sil (show l b ≠ 0 from lb ())
    obtain ⟨⟨C,Z⟩,hC,v⟩ := f _ l0 c
    exact ⟨C,hC,test_variation (congrArg Prod.fst v),fun _ => s.lift_derivative l l0 v⟩
  obtain ⟨C,hC,t⟩ := m _ (tested g hB) c
  exact ⟨C,hC,test_variation t,fun u => (sil u).elim⟩

end Single
end Rank41.Extn

#print axioms Rank41.Extn.Single.flows_general
