import ExtnJet

/-! # The differentiated exchange on the support of a match -/

noncomputable section
namespace Rank41.Extn
open Module Matrix Rank41.Incidence Radial Motion Pencil Filter
variable {n : ℕ} (r : Radial n)

variable {r} {b c : V} {B C U W : r.pairSpace} {p q u v : T}

namespace Single

def rowDerivative (s : Single r) (b c : V) (B C : r.pairSpace) : T →ₗ[ℂ] V :=
  (s.σ b).comp (variation r b c B C) + (s.σ c).comp (r.shot b B)

def field (s : Single r) (c : V) (x : T) (w : Words n) :=
  vecMulVec x.1 (s.σ c w) + s.β c w • s.T₀ x.1

variable {s : Single r}

theorem Jet.response (j : s.Jet b c B C) (g : r.Covered) (m : B ∈ r.onPlane b)
    (x y : T) :
    vecMulVec y.1 (s.rowDerivative b c B C x) + s.derivative b c B C x • s.T₀ y.1 =
      r.decode (r.panel b y) (r.shot b C x) + s.field c x (r.shot b B y) +
        s.field c y (r.shot b B x) := by
  have a : r.decode (r.panel b y) (variation r b c B C x) =
      vecMulVec y.1 (s.σ b (variation r b c B C x)) +
      s.β b (variation r b c B C x) • s.T₀ y.1 := by
    rw [r.read_panel (j.inSpace x),s.read _ _ _ (j.inSpace x)]
  have e : r.decode (r.panel b y) (samples r c B x) = s.field c x (r.shot b B y) := by
    change r.decode (r.panel b y) (send r.F (r.surface c x.1) B.val) = _
    rw [r.decode_exchange,← r.shot_apply b B y,s.read _ _ _ (r.shot_simult g m ⟨y,rfl⟩)]
    rfl
  simp only [rowDerivative,derivative,LinearMap.add_apply,LinearMap.comp_apply,
    vecMulVec_add,add_smul]
  have e' : r.decode (r.panel b y) (r.shot b C x) + s.field c x (r.shot b B y) =
      r.decode (r.panel b y) (variation r b c B C x) := by
    rw [← e,← map_add]
    rfl
  rw [e',a]
  unfold field
  abel

theorem Jet.balance (j : s.Jet b c B C) (g : r.Covered) (m : B ∈ r.onPlane b) :
    Balanced s.T₀ (s.rowDerivative b c B C) (s.derivative b c B C) := by
  intro x y
  rw [j.response g m,j.response g m,r.shot_apply b C,r.shot_apply b C,r.decode_exchange]
  abel

theorem Jet.exchange (j : s.Jet b c B C) (g : r.Covered) (m : B ∈ r.onPlane b)
    (x y : T) :
    r.decode (r.panel b x) (r.shot b C y) + s.field c y (r.shot b B x) +
      s.field c x (r.shot b B y) = s.derivative b c B C y • s.T₀ x.1 := by
  rw [← j.response g m,(j.balance g m).zero s.red,
    LinearMap.zero_apply,vecMulVec_zero,zero_add]

theorem Jet.matched (j : s.Jet b c B C) (g : r.Covered) (m : B ∈ r.onPlane b)
    (e : s.β b (r.shot b B v) • s.T₀ p.1 = s.β b (r.shot b B q) • s.T₀ u.1) :
    s.derivative b c B C v • s.T₀ p.1 = s.derivative b c B C q • s.T₀ u.1 := by
  by_cases sil : s.silent b B
  · rw [j.quiet sil]
    simp
  unfold silent at sil
  push Not at sil
  obtain ⟨z,nz⟩ := sil
  let l := s.derivative b c B C
  let k := (s.β b).comp (r.shot b B)
  have kl := s.tied g m
  have ll := (j.balance g m).tied s.red
  have hz : k z ≠ 0 := nz
  by_cases zero : s.T₀ z.1 = 0
  · have zo (x : T) : s.T₀ x.1 = 0 := by
      have a : k z • s.T₀ x.1 = k x • s.T₀ z.1 := kl x z
      rw [zero,smul_zero] at a
      exact (smul_eq_zero.mp a).resolve_left hz
    rw [zo p,zo u,smul_zero,smul_zero]
  have mul (x) : k z * l x = l z * k x := by
    apply sub_eq_zero.mp
    suffices h : (k z * l x - l z * k x) • s.T₀ z.1 = 0 from (smul_eq_zero.mp h).resolve_right zero
    rw [sub_smul,mul_smul,mul_smul]
    have a : l x • s.T₀ z.1 = l z • s.T₀ x.1 := ll z x
    have d : k x • s.T₀ z.1 = k z • s.T₀ x.1 := kl z x
    rw [a,d,smul_comm,sub_self]
  change l v • s.T₀ p.1 = l q • s.T₀ u.1
  change k v • _ = k q • _ at e
  suffices h : k z • (l v • s.T₀ p.1 - l q • s.T₀ u.1) = 0 from
    sub_eq_zero.mp ((smul_eq_zero.mp h).resolve_left hz)
  rw [smul_sub,smul_smul,smul_smul,mul,mul,mul_smul,mul_smul,e,sub_self]

theorem field_match (s : Single r) (g : r.Covered) (f : s.Flows b) (m : B ∈ r.onPlane b)
    (k : ∀ i, r.F.right i U.val = 0 → r.F.right i B.val = 0)
    (a : r.shot b U p = r.shot b W q) (d : r.shot b U u = r.shot b W v) (c : V) :
    s.field c p (r.shot b B v) + s.field c v (r.shot b B p) =
      s.field c u (r.shot b B q) + s.field c q (r.shot b B u) := by
  obtain ⟨C,j⟩ := f B m c
  have x := match_decode k a d
  rw [s.square g m,s.square g m] at x
  have y := match_decode (fun i h => j.support i (k i h)) a d
  have e := j.matched g m x
  rw [← j.exchange g m,← j.exchange g m,y,add_assoc,add_assoc] at e
  exact (add_comm _ _).trans ((add_left_cancel e).trans (add_comm _ _))

end Single
end Rank41.Extn

#print axioms Rank41.Extn.Single.field_match
