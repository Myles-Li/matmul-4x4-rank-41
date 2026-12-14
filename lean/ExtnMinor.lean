import ExtnUnique

/-! # Determinants from matched pairs of diagonal maps -/

noncomputable section
namespace Rank41.Extn
open Module Matrix Rank41.Incidence Radial Motion Pencil Filter
variable {n : ℕ} (r : Radial n)

abbrev Two := ℂ × ℂ
def e₁ : Two := (1,0)
def e₂ : Two := (0,1)
abbrev Pair := Two →ₗ[ℂ] T

def diagonal (a : Fin n → Form) (u : Words n) : T →ₗ[ℂ] Words n :=
  LinearMap.pi fun i => u i • a i

theorem diagonal_apply (a : Fin n → Form) (u : Words n) (x : T) (i : Fin n) :
    diagonal a u x i = u i * a i x := rfl

def rightWord (r : Radial n) (B : r.pairSpace) : Words n := fun i => r.F.right i B.val

theorem diagonal_shot (r : Radial n) (b : V) (B : r.pairSpace) :
    diagonal (reads r b) (rightWord r B) = r.shot b B := by
  apply LinearMap.ext
  intro x
  funext i
  exact mul_comm _ _

def minor (x y z w : T) := blend x w - blend y z

theorem minor_apply (x y z w : T) (l : Form) :
    minor x y z w l = l x • w + l w • x - (l y • z + l z • y) := rfl

theorem minor_eval (x y z w : T) (l : Form) :
    l (minor x y z w l) = 2 * (l x * l w - l y * l z) := by
  simp only [minor_apply,map_sub,map_add,map_smul,smul_eq_mul]
  ring

theorem sym_minor (x y z w : T) : Sym (minor x y z w) :=
  symmetric.sub_mem (sym_blend x w) (sym_blend y z)

def quadWave (Q : Quad) : Wave := Q.comp
  (show V →ₗ[ℂ] Form from
    { toFun := fun a => (dotLeft a).comp head
      map_add' := fun a b => LinearMap.ext fun x => add_dotProduct a b x.1
      map_smul' := fun c a => LinearMap.ext fun x => smul_dotProduct c a x.1 })

theorem quadWave_minor (x y z w : T) :
    quadWave (minor x y z w) = pair x w - pair y z := by
  apply LinearMap.ext
  intro a
  change minor x y z w ((dotLeft a).comp head) = _
  rw [minor_apply,LinearMap.sub_apply,pair_apply,pair_apply]
  change (a ⬝ᵥ x.1) • w + (a ⬝ᵥ w.1) • x - ((a ⬝ᵥ y.1) • z + (a ⬝ᵥ z.1) • y) = _
  rw [dotProduct_comm a x.1,dotProduct_comm a w.1,dotProduct_comm a y.1,dotProduct_comm a z.1]

def toWave : Quad →ₗ[ℂ] Wave where
  toFun := quadWave
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {a : Fin n → Form} {u v : Words n} {x y z w : T}

theorem matched_minor (h : diagonal a u x = diagonal a v z)
    (k : diagonal a u y = diagonal a v w) {i : Fin n} (s : u i ≠ 0 ∨ v i ≠ 0) :
    a i (minor x y z w (a i)) = 0 := by
  have h₁ : u i * a i x = v i * a i z := congrFun h i
  have h₂ : u i * a i y = v i * a i w := congrFun k i
  rw [minor_eval]
  rcases s with n|n
  · apply (mul_eq_zero.mp (show u i * _ = 0 from ?_)).resolve_left n
    linear_combination 2 * (a i w) * h₁ - 2 * (a i z) * h₂
  apply (mul_eq_zero.mp (show v i * _ = 0 from ?_)).resolve_left n
  linear_combination 2 * (a i y) * h₁ - 2 * (a i x) * h₂

def determinant (P L : Pair) := minor (P e₁) (P e₂) (L e₁) (L e₂)

theorem two_eval (P : Pair) (x : Two) : P x = x.1 • P e₁ + x.2 • P e₂ := by
  rw [← map_smul,← map_smul,← map_add]
  exact congrArg P (Prod.ext (show x.1 = x.1*1+x.2*0 by ring)
    (show x.2 = x.1*0+x.2*1 by ring))

theorem dim_two : finrank ℂ Two = 2 := by rw [finrank_prod,finrank_self]

theorem determinant_ne {P L : Pair} (f : LinearPencil.Free P L) : determinant P L ≠ 0 := by
  intro z
  have e : bracket P L e₁ e₂ = 0 := by
    rw [bracket_apply,← quadWave_minor]
    exact (congrArg toWave z).trans (map_zero toWave)
  have n : e₁ ≠ 0 := fun h => one_ne_zero (congrArg Prod.fst h : (1:ℂ) = 0)
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (bracket_ne P L f.left
    (fun _ n c h => n (f.apart c _ h)) e₁ n e₂ e)
  exact zero_ne_one ((mul_zero c).symm.trans (show c * 0 = (1:ℂ) from congrArg Prod.snd hc))


theorem determinant_zero {P L : Pair} (f : LinearPencil.Free P L) {l : Form}
    (z : determinant P L l = 0) (x : Two) : l (P x) = 0 ∧ l (L x) = 0 := by
  have e : ∀ x y, l (P x) • L y + l (L y) • P x = l (P y) • L x + l (L x) • P y := by
    unfold determinant at z
    rw [minor_apply] at z
    intro u v
    rw [two_eval P u,two_eval L v,two_eval P v,two_eval L u]
    simp only [map_add,map_smul,smul_add,add_smul,smul_eq_mul,smul_smul]
    apply sub_eq_zero.mp
    calc
      _ = (u.1*v.2-u.2*v.1) •
          (l (P e₁) • L e₂ + l (L e₂) • P e₁ - (l (P e₂) • L e₁ + l (L e₁) • P e₂)) := by module
      _ = 0 := by rw [z,smul_zero]
  refine ⟨linear_vanish dim_two.ge P L (fun _ n c h => n (f.apart c _ h)) l e x,
    linear_vanish dim_two.ge L P ?_ l (fun a b => by rw [add_comm,e b a,add_comm]) x⟩
  intro y ny
  exact reverse_ne (fun k => ny (f.left (k.trans (map_zero P).symm))) (fun c h => ny (f.apart c y h))

end Rank41.Extn
#print axioms Rank41.Extn.determinant_zero
