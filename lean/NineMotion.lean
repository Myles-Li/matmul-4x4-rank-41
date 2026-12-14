import NineReduction

/-! # First variations preserving a prescribed word support -/

noncomputable section
namespace Rank41.Nine
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv
open CoefficientRankSum RectangularCompletion

variable {r s : Radial 40} {t : Twv.Frame r}


variable {F : Square ℂ (Fin 40)} {i j : Fin 40}

def fixed (F : Square ℂ (Fin 40)) (i j : Fin 40) (I : Finset (Fin 40)) :
    Submodule ℂ (Tensor 40) where
  carrier := {T | T ∈ system F i j ∧ T (normal F i j) = 0 ∧
    ∃ w, Carries F i j T w ∧ ∀ a ∈ I, w a = 0}
  zero_mem' := by
    refine ⟨Submodule.zero_mem _,rfl,0,?_,fun _ _ => rfl⟩
    intro M h
    have z : blocks F M 0 = 0 := by ext; simp [blocks,decodeRow]
    rw [z]
    simp [stack]
    funext k
    simp [ev]
  add_mem' := by
    rintro T U ⟨a,c,v,f,k⟩ ⟨b,d,w,g,l⟩
    exact ⟨Submodule.add_mem _ a b,by rw [LinearMap.add_apply,c,d,zero_add],
      v+w,f.add g,fun i x => by rw [Pi.add_apply,k i x,l i x,zero_add]⟩
  smul_mem' := by
    rintro z T ⟨a,c,v,f,k⟩
    exact ⟨Submodule.smul_mem _ z a,by rw [LinearMap.smul_apply,c,smul_zero],
      z • v,f.smul z,fun i x => by rw [Pi.smul_apply,k i x,smul_zero]⟩

def RegularAt (F : Square ℂ (Fin 40)) (y : V) :=
  ∀ I i j, Twv.Peak (fixed F i j I) y

theorem select_regular (F : Square ℂ (Fin 40)) : Selectable (RegularAt F) :=
  all_selectable (fun I y => ∀ i j, Twv.Peak (fixed F i j I) y)
    (fun I => select_many (X := Datum 40) (n := 40) (fun i j => fixed F i j I))

theorem vary (p : RegularAt r.F r.y) {T : Tensor 40} (a : T ∈ system r.F r.i r.j)
    (z : T (axis0 r) = 0) (y : T r.y = 0) {w : Words 40} (h : Carries r.F r.i r.j T w)
    (c : V) :
    ∃ U, Compatible r.F r.i r.j U ∧ U (axis0 r) = 0 ∧ U r.y = T c ∧
      ∃ v, Carries r.F r.i r.j U v ∧ ∀ i, w i = 0 → v i = 0 := by
  let I := Finset.univ.filter fun i => w i = 0
  have f : T ∈ fixed r.F r.i r.j I := ⟨a,z,w,h,fun _ k => (Finset.mem_filter.mp k).2⟩
  obtain ⟨U,⟨u,l,v,q,m⟩,e,_⟩ := (p I r.i r.j).spread f y c
  exact ⟨U,u,l,e,v,q,fun i d => m i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,d⟩)⟩

end Rank41.Nine

#print axioms Rank41.Nine.select_regular
#print axioms Rank41.Nine.vary
