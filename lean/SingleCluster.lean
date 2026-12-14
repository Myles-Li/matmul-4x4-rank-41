import InvertibleFrame

/-! # Incompatible rank-one corrections to a common column -/

noncomputable section
namespace Rank41
open Module Matrix Rank41.Incidence

open CoefficientRankSum RectangularCompletion


variable {ι : Type} [Fintype ι] (F : Square ℂ ι) (S : Finset ι) {i : ι} {u : V}

def Cluster (i : ι) (u : V) : Prop :=
  ∀ k ∈ S, ∃ t : ℂ, ∃ w : V, first F k = t • first F i + vecMulVec u w

omit [Fintype ι] in
theorem read_cluster {i k : ι} {t : ℂ} {u w : V}
    (eq : first F k = t • first F i + vecMulVec u w) (x y : V) :
    F.left k (vecMulVec x y) = t * F.left i (vecMulVec x y) + (w ⬝ᵥ y) * (x ⬝ᵥ u) := by
  rw [read_outer,read_outer,← first_entries,← first_entries,eq,add_mulVec,smul_mulVec,
    outer_apply,dotProduct_add,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul]

theorem cluster_silent (h : Correct F) (r : (first F i).rank = 4) (nu : u ≠ 0)
    (cl : Cluster F S i u) : 29 + S.card ≤ Fintype.card ι := by
  by_cases prop : ∀ j ∈ S, ∃ c : ℂ, first F j = c • first F i
  · have ny : (Pi.single 0 (1 : ℂ) : V) ≠ 0 := by simp
    obtain ⟨y,hy⟩ := high_range _ r (Pi.single 0 1)
    obtain ⟨b,hb,_,_,nb⟩ := common_zero_three (evalCol (F.left i) y) 0 0
    have yn : y ≠ 0 := by rintro rfl; exact ny (hy.symm.trans (map_zero _))
    obtain ⟨j,hj⟩ : ∃ j, F.left j (vecMulVec b y) ≠ 0 := by
      by_contra! no
      exact vecMulVec_ne_zero nb yn (left_separates F h _ no)
    obtain ⟨x,d,e,c,f⟩ := invertible_frame F r y b (fun z => ny (hy.symm.trans z)) hb hj
    obtain ⟨a,l,g,k,fr,m⟩ := Incidence.maximize f
    apply silent_limit h (Incidence.general fr m)
    intro j jS
    obtain ⟨s,eq⟩ := prop j jS
    rw [read_outer,← first_entries,eq,smul_mulVec,dotProduct_smul,first_entries,
      ← read_outer,fr.ax,smul_zero]
  · push Not at prop
    obtain ⟨j,jS,nj⟩ := prop
    obtain ⟨t,w,eq⟩ := cl j jS
    have nw : w ≠ 0 := by rintro rfl; exact nj t (by simpa using eq)
    let P := (Submodule.span ℂ {u}).comap (first F i).mulVecLin
    have pn : P ≠ ⊤ := by
      intro bad
      have all : (Submodule.span ℂ {u}) = ⊤ := by
        apply top_unique
        intro a _
        obtain ⟨v,rfl⟩ := high_range _ r a
        exact show v ∈ P by rw [bad]; trivial
      have d := finrank_span_singleton (K := ℂ) nu
      rw [all,finrank_top,dimV] at d
      contradiction
    have kn : perp w ≠ ⊤ := by
      intro bad
      have d := perp_dim nw
      rw [bad,finrank_top,dimV] at d
      contradiction
    obtain ⟨y,hy,ky⟩ := avoid_two pn kn
    change first F i *ᵥ y ∉ Submodule.span ℂ {u} at hy
    have ay : first F i *ᵥ y ≠ 0 := fun z => hy (by rw [z]; exact Submodule.zero_mem _)
    obtain ⟨a,au,aa⟩ := independent_test hy
    obtain ⟨l,hl⟩ := normalized_dot nu
    let b := l - ((l ⬝ᵥ (first F i *ᵥ y)) • a)
    have nz : b ⬝ᵥ u ≠ 0 := by
      unfold b
      rw [sub_dotProduct,smul_dotProduct,au,smul_zero,sub_zero,dotProduct_comm,hl]
      exact one_ne_zero
    have hb : F.left i (vecMulVec b y) = 0 := by
      rw [read_outer,← first_entries]
      unfold b
      rw [sub_dotProduct,smul_dotProduct,aa,smul_eq_mul,mul_one,sub_self]
    have hj : F.left j (vecMulVec b y) ≠ 0 := by
      rw [read_cluster F eq,hb,mul_zero,zero_add]
      exact mul_ne_zero ky nz
    obtain ⟨x,d,e,c,f⟩ := invertible_frame F r y b ay hb hj
    obtain ⟨x',y',d',e',fr,m⟩ := Incidence.maximize f
    have xu : x' ⬝ᵥ u = 0 := by
      have a := fr.nx
      have b := fr.ne
      rw [read_cluster F eq,fr.ax,mul_zero,zero_add] at a
      rw [read_cluster F eq,fr.ae,mul_zero,zero_add] at b
      exact (mul_eq_zero.mp a).resolve_left (fun z => by simp [z] at b)
    apply silent_limit h (Incidence.general fr m)
    intro k hk
    obtain ⟨s,z,hk'⟩ := cl k hk
    rw [read_cluster F hk',fr.ax,xu,mul_zero,mul_zero,add_zero]

theorem no_cluster (h : Correct F) (size : Fintype.card ι ≤ 40)
    (r : (first F i).rank = 4) (nu : u ≠ 0)
    (low : ∀ k ∉ S, (first F k).rank ≤ 1) (cl : Cluster F S i u) : False := by
  have a := cluster_silent F S h r nu cl
  obtain ⟨w,hw⟩ := virtual_three _ r nu
  have m : ∀ k ∈ S, ∃ c : ℂ, (first F k - c • (first F i - vecMulVec u w)).rank ≤ 1 := by
    intro k hk
    obtain ⟨c,v,eq⟩ := cl k hk
    refine ⟨c,?_⟩
    rw [eq,smul_sub,add_sub_sub_cancel,← vecMulVec_smul,← vecMulVec_add]
    exact Matrix.rank_vecMulVec_le _ _
  have b := many_corrections F h size hw S low m
  omega

end Rank41

#print axioms Rank41.no_cluster
