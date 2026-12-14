import PlainSlice

/-! # Recovering the ordered terms on a single direction -/

noncomputable section
namespace Rank41.Twv
open Module Matrix Rank41.Incidence Rank41.Radial
open Pencil Restriction CoefficientRankSum RectangularCompletion

namespace Pencil2
variable {X E Z D : Type}
    [AddCommGroup X] [Module ℂ X]
    [AddCommGroup E] [Module ℂ E]
    [AddCommGroup Z] [Module ℂ Z]
    [AddCommGroup D] [Module ℂ D]

namespace System
variable (s : System X E Z D) {b : D →ₗ[ℂ] ℂ}

theorem score_mixed {x : X} (m : x ∈ s.W) {e : E} (h : e ∈ s.atRow b) :
    s.F x e ∈ s.atScore b := by
  obtain ⟨y,p⟩ := (show strip b e ∈ LinearMap.range s.R from h)
  have z := s.mixed m y
  rw [p] at z
  have eq : (s.F x).comp (strip b e) = strip b (s.F x e) :=
    LinearMap.ext fun u => map_smul (s.F x) (b u) e
  rwa [eq] at z

theorem score_full (l : s.atRow b = ⊤) : s.Y ≤ s.atScore b :=
  spread_le fun _ m _ => s.score_mixed m (l.ge Submodule.mem_top)

theorem score_order [FiniteDimensional ℂ E] [FiniteDimensional ℂ Z]
    (n : b ≠ 0) {d k : ℕ} (dim : finrank ℂ (s.atRow b) = d)
    (cost : Fintype.card (PairsOf d) ≤ k) :
    ∃ B : Submodule ℂ Z, finrank ℂ B ≤ finrank ℂ (s.atScore b) + k ∧
      ∀ x ∈ (s.cut b).W, ∀ e ∈ s.atRow b, s.F x e ∈ B := by
  obtain ⟨v,hv⟩ := unit_at n
  let A := (s.cut b).W
  have eq (x : A) : strip b (s.R x.val v) = s.R x.val :=
    supported_strip hv fun u l => LinearMap.congr_fun (LinearMap.mem_ker.mp x.property) ⟨u,l⟩
  let R : A → s.atRow b := fun x => ⟨s.R x.val v, x.val,(eq x).symm⟩
  have sur : Function.Surjective R := by
    rintro ⟨e,y,p⟩
    refine ⟨⟨y,s.present p⟩,Subtype.ext ?_⟩
    change s.R y v = e
    rw [p,strip_at,hv,one_smul]
  let G (x : A) := (s.F x.val).domRestrict (s.atRow b)
  have inside (x y : A) : G x (R y) + G y (R x) ∈ s.atScore b := by
    have g := s.symm x.val y.val
    rw [← eq x,← eq y] at g
    change strip b (s.F x.val _ + s.F y.val _) ∈ s.S
    rw [map_add]
    have c (z : X) (e : E) : strip b (s.F z e) = (s.F z).comp (strip b e) :=
      LinearMap.ext fun u => (map_smul (s.F z) (b u) e).symm
    rwa [c,c]
  obtain ⟨B,l,a⟩ := ordered_space dim cost R sur G (s.atScore b) inside
  exact ⟨B,l,fun x m e p => a ⟨x,m⟩ ⟨e,p⟩⟩

theorem score_two [FiniteDimensional ℂ E] [FiniteDimensional ℂ Z]
    (n : b ≠ 0) (l : s.atRow b = ⊤) :
    finrank ℂ (s.cut b).Y ≤ finrank ℂ (s.atScore b) + 1 := by
  obtain ⟨B,k,h⟩ := s.score_order n (d := 2) (k := 1)
    (by rw [l,finrank_top,s.two]) (by decide)
  exact (Submodule.finrank_mono (spread_le (F := s.F) (W := (s.cut b).W)
    (B := B) (fun x m e => h x m e (l.ge Submodule.mem_top)))).trans k

theorem score_one [FiniteDimensional ℂ X] [FiniteDimensional ℂ E] [FiniteDimensional ℂ Z]
    (n : b ≠ 0) (l : finrank ℂ (s.atRow b) = 1) :
    finrank ℂ (s.cut b).W ≤ finrank ℂ (s.atScore b) + 4 := by
  obtain ⟨e,m,v⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show s.atRow b ≠ ⊥ by intro h; rw [h,finrank_bot] at l; contradiction)
  obtain ⟨B,k,h⟩ := s.score_order n (k := 0) l (by decide)
  have u : ((s.cut b).W.map (s.F.flip e)) ≤ B := by
    rintro _ ⟨x,t,rfl⟩
    exact h x t e m
  have a := (Submodule.finrank_mono u).trans k
  have j := balance (s.cut b).W (s.F.flip e)
  have f := Submodule.finrank_mono (inf_le_right (a := (s.cut b).W)
    (b := LinearMap.ker (s.F.flip e)))
  have w := (s.F.flip e).finrank_range_add_finrank_ker
  rw [s.fourteen] at w
  have i := s.single e v
  omega

end System

end Pencil2

end Rank41.Twv

#print axioms Rank41.Twv.Pencil2.System.score_two
#print axioms Rank41.Twv.Pencil2.System.score_one
