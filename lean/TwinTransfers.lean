import TwinChart
import TightProjection

/-! # Recovering a reflected input from a vanishing pairing -/

noncomputable section
namespace Rank41.Radial
open Module Matrix Rank41.Incidence
variable {n : ℕ} (r : Radial n)


open Pencil

def VanishesOn (C L : Mat4) :=
  ∀ w ∈ r.S, pairing C (r.decode L w) = 0

def Transfers (C L D : Mat4) :=
  ∀ w : Word ℂ (Fin n), (∀ i ∈ r.I, w i = 0) → pairing D (out r.F w) = pairing C (r.decode L w)

variable {C D L : Mat4}

theorem transfer_exists (h : r.VanishesOn C L) : ∃ D, r.Transfers C L D := by
  obtain ⟨g,hg⟩ := (testOut r.F r.I).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (test_surjective _ _ r.fills))
  let d : LabelRead := (pairing C).comp ((r.decode L).comp
    (g.comp (LinearMap.inl ℂ Mat4 (↥r.I → ℂ))))
  refine ⟨entries d,?_⟩
  intro w hw
  have e : testOut r.F r.I w = (out r.F w,0) :=
    Prod.ext rfl (funext (fun i => hw _ i.property))
  have b : g (out r.F w,0) - w ∈ r.S := by
    rw [show r.S = LinearMap.ker (testOut r.F r.I) from rfl,LinearMap.mem_ker,map_sub,e]
    exact sub_eq_zero.mpr (LinearMap.congr_fun hg _)
  have t := h _ b
  rw [map_sub,map_sub,sub_eq_zero] at t
  rw [pairing_entries]
  exact t

theorem transfer_word {s : Radial n} (t : r.Mirror s) (a : r.Transfers C L D)
    (k : Respects r.F r.X L) : send s.F s.X D = send s.F (trMat L) C := by
  funext i
  rw [send_apply,send_apply,t.left,t.left,t.right,t.right]
  have e : trMat s.X = r.X := by rw [X,t.sx,t.sy,tr_outer]
  rw [e,show trMat (trMat L) = L from rfl,pairing_swap,pairing_swap (r.F.output i)]
  by_cases b : r.F.left i r.X = 0
  · rw [b,k _ b,zero_mul,zero_mul]
  have m := a _ (r.off_single (show i ∉ r.I from fun h => b (r.silent _ h)))
  have u : r.scale L (Pi.single i 1) =
      (r.F.left i L / r.F.left i r.X) • Pi.single i 1 := by
    funext j
    by_cases ne : j = i
    · subst j; simp
    · simp [ne]
  rw [(r.on_single i).1,decode,LinearMap.comp_apply,u,map_smul,(r.on_single i).1,
    map_smul,smul_eq_mul] at m
  rw [m,← mul_assoc,mul_div_cancel₀ _ b]

theorem off_send (k : Respects r.F r.X L) (B : Mat4) :
    ∀ i ∈ r.I, send r.F L B i = 0 :=
  fun i h => by rw [send_apply,k i (r.silent i h),zero_mul]

theorem transfer_zero (a : r.Transfers C L D) (k : Respects r.F r.X L)
    {T B : Mat4} (p : Respects r.F r.X T) (v : r.VanishesOn C T) (z : L * B = 0) :
    pairing D (T * B) = 0 := by
  have s : send r.F L B ∈ r.S :=
    (r.memS _).mpr ⟨(recover _ r.correct _ _).trans z,r.off_send k B⟩
  rw [← recover _ r.correct,a _ (r.off_send p B),decode_exchange]
  exact v _ s

end Rank41.Radial

#print axioms Rank41.Radial.transfer_exists
#print axioms Rank41.Radial.transfer_word
#print axioms Rank41.Radial.transfer_zero
