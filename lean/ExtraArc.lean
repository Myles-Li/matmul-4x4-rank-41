import ExtraLine

/-! # A spanning polynomial family of degree at least three in dimension thirteen -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter

open Poles
variable {r : Radial 40} {s : Split r} {b : V} {B : r.pairSpace} {J : Finset (Fin 40)}


structure Arc (s : Split r) where
  a : V
  b : V
  z : V
  u : ℂ → r.pairSpace
  v : r.pairSpace
  d : ℕ
  trial : Trial r s
  line : Line r a b z
  curve : Runs u d v
  degree : 3 ≤ d
  finite : ∀ t : ℂ, u t ∈ r.onPlane (a+t • b)
  nv : v ≠ 0
  inf : Point r s b
  base : v ∈ r.onPlane b
  nz : ∀ t : ℂ, u t ≠ 0
  unique : ∀ t : ℂ, finrank ℂ (r.onPlane (a+t • b)) = 1
  span : scores u = ⊤
  rows : RowsOpen r.F z
  outside : Outside (ground r.F) z

theorem Trial.arc (t : Trial r s) (o : Outside (Minor.walls r.F) r.y)
    (gg : Outside (fun J => ann (ground r.F J)) r.y)
    (w : Outside (Poles.walls r.F) r.y) {P : V → Prop} (p : General P) :
    ∃ f : Arc s, P f.b := by
  let : AddCommGroup (actual r) := Module.addCommMonoidToAddCommGroup ℂ
  have large := (Submodule.finrank_le (actual r)).trans_lt t.more
  let H := Sum.elim (guards r.F) (ground r.F)
  let J := {i // H i ≠ ⊤}
  have can (i : J) : ¬perp r.y ≤ H i.val := by
    obtain ⟨i,ne⟩ := i
    cases i with
    | inl i => exact can_avoid w i ne
    | inr i =>
      intro k
      let D := ground r.F i
      change ¬D = ⊤ at ne
      have l := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr ne)
      rw [finrank_top,dimV] at l
      have a : perp r.y = D := Submodule.eq_of_le_of_finrank_le k
        ((Nat.le_of_lt_succ l).trans (perp_dim r.g.toFrame.right_ne).ge)
      have m : r.y ∈ ann D := ann_iff.mpr fun x hx => show r.y ⬝ᵥ x = 0 from a.ge hx
      have d := ann_dim D
      have j : ann D = ⊤ := gg i m
      rw [j,finrank_top,dimV,← a,perp_dim r.g.toFrame.right_ne] at d
      contradiction
  obtain ⟨b,Q,pb,pt,hQ,high⟩ := t.choose_line p (fun i : J => H i.val) can
  obtain ⟨a,u,d,v,ha,run,nv,bv,nu,e,shift⟩ := moving_section (action r) large b hQ
  obtain ⟨z,l,avo⟩ := high a ha
  have k : v ∈ r.onPlane b := LinearMap.mem_ker.mpr (congrArg Subtype.val bv)
  have m (x) : u x ∈ r.onPlane (a+x • b) := LinearMap.mem_ker.mpr (congrArg Subtype.val (e x))
  have dk (x : ℂ) : finrank ℂ (r.onPlane (a+x • b)) = 1 := by
    have gu : Guarded r s (a+x • b) z :=
      ⟨t,l.free_at x,o,l.sharp,l.nz,l.yz,l.zero_at x⟩
    apply gu.unique (l.move x) (m x) (nu x)
    intro c
    obtain ⟨u,hu⟩ := shift x c
    exact ⟨u,congrArg Subtype.val hu⟩
  have span := kernel_span (A := action r a) large run nv bv nu
    (fun x => by rw [← map_smul,← map_add,e]) (by rw [in_kernel]; exact pt.dim)
    (fun x => by rw [← map_smul,← map_add,in_kernel]; exact dk x)
  have j := scores_bound run
  rw [span,finrank_top] at j
  have four := actual_bound t.no large
  exact ⟨⟨a,b,z,u,v,d,t,l,run,by omega,m,nv,pt,k,nu,dk,span,
    fun i h => by_contradiction fun n => avo ⟨.inl i,n⟩ h,
    fun i h => by_contradiction fun n => avo ⟨.inr i,n⟩ h⟩,pb⟩

end Rank41.Extra

#print axioms Rank41.Extra.Trial.arc
