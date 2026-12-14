import NarrowVariation

/-! # The quotient by an injective six-dimensional transfer -/

noncomputable section
namespace Rank41.Motion
open Module Matrix Rank41.Incidence

open Filter


variable {Y : Type} [AddCommGroup Y] [Module ℂ Y] [FiniteDimensional ℂ Y]
    {f g : T →ₗ[ℂ] Y} {R : T →ₗ[ℂ] V} {D Z : Submodule ℂ Y}

abbrev radial := LinearMap.ker head
abbrev projZ (f : T →ₗ[ℂ] Y) (Z : Submodule ℂ Y) :=
  Z.map (LinearMap.range f).mkQ

theorem dim_projZ (hd : finrank ℂ D = 8)
    (hf : Function.Injective f) (m : LinearMap.range f ≤ D) (n : Z ≤ D) :
    finrank ℂ (projZ f Z) ≤ 2 := by
  let L := (LinearMap.range f).mkQ.domRestrict D
  have s : projZ f Z ≤ LinearMap.range L := by
    rintro _ ⟨u,hu,rfl⟩
    exact ⟨⟨u,n hu⟩,rfl⟩
  have a : LinearMap.range (f.codRestrict D fun u => m ⟨u,rfl⟩) ≤ LinearMap.ker L := by
    rintro _ ⟨u,rfl⟩
    exact (Submodule.Quotient.mk_eq_zero _).mpr (show f u ∈ LinearMap.range f from ⟨_,rfl⟩)
  have b := Submodule.finrank_mono a
  rw [LinearMap.finrank_range_of_inj (f := f.codRestrict D fun u => m ⟨u,rfl⟩)
    (fun _ _ e => hf (congrArg Subtype.val e)),dimT] at b
  have c := L.finrank_range_add_finrank_ker
  apply (Submodule.finrank_mono s).trans
  omega

def RadialInj (g : T →ₗ[ℂ] Y) := ∀ t : T, t.1 = 0 → g t = 0 → t = 0

theorem avoid_overlap (h : Vary f g R) (hz : finrank ℂ Z = 4)
    (hf : Function.Injective f) (line : ∀ u, f u ∈ Z ↔ R u = 0)
    (rad : ∀ p : T, p.1 = 0 → R p = 0 → p = 0)
    (m : LinearMap.range g ≤ Z) (hg : RadialInj g)
    (q : radial) (hq : q ≠ 0) (hit : (LinearMap.range f).mkQ (g q.val) = 0) : False := by
  obtain ⟨p,hp⟩ := (Submodule.Quotient.mk_eq_zero _).mp hit
  apply narrow_variation h Z hz hf line m hp
  intro ep
  have t := rad p ep ((line p).mp (by rw [hp]; exact m ⟨_,rfl⟩))
  rw [t,map_zero] at hp
  exact hq (Subtype.ext (hg _ q.property hp.symm))

def reduced (f g : T →ₗ[ℂ] Y) (m : LinearMap.range g ≤ Z) : radial →ₗ[ℂ] projZ f Z :=
  (((LinearMap.range f).mkQ.comp g).domRestrict radial).codRestrict (projZ f Z)
    fun q => ⟨_,m ⟨q.val,rfl⟩,rfl⟩

theorem two_narrow (hd : finrank ℂ D = 8) (hz : finrank ℂ Z = 4)
    (n : Z ≤ D) (hf : Function.Injective f) (md : LinearMap.range f ≤ D)
    (line : ∀ u, f u ∈ Z ↔ R u = 0) (rad : ∀ p : T, p.1 = 0 → R p = 0 → p = 0)
    {k : T →ₗ[ℂ] Y} (m : LinearMap.range g ≤ Z) (l : LinearMap.range k ≤ Z)
    (h : Vary f g R) (hg : RadialInj g)
    (all : ∀ c : ℂ, Vary f (k - c • g) R ∧ RadialInj (k - c • g)) : False := by
  have a := dim_projZ hd hf md n
  rcases singular_member (reduced f g m) (reduced f k l) (by rw [radial,tail_dim]; decide)
      (by rw [radial,tail_dim]; exact a) with ⟨q,nq,e⟩ | ⟨c,q,nq,e⟩
  · exact avoid_overlap h hz hf line rad m hg q nq (congrArg Subtype.val e)
  have sub : LinearMap.range (k - c • g) ≤ Z := by
    rintro _ ⟨u,rfl⟩
    exact Z.sub_mem (l ⟨u,rfl⟩) (Z.smul_mem c (m ⟨u,rfl⟩))
  apply avoid_overlap (all c).1 hz hf line rad sub (all c).2 q nq
  rw [LinearMap.sub_apply,LinearMap.smul_apply,map_sub,map_smul,sub_eq_zero]
  exact congrArg Subtype.val e

end Rank41.Motion

#print axioms Rank41.Motion.two_narrow
