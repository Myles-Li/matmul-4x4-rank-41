import ExtraPoint

/-! # One physical correction works on every plane -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter

variable {n : ℕ} {r : Radial n} {b : V} {B : r.pairSpace} {w : Words n}


namespace Split
variable (s : Split r)

theorem base : s.K r.y = 0 := by
  apply LinearMap.ext
  intro a
  obtain ⟨i,j,k,l,e⟩ := r.span4 a
  have m : r.surface r.y a = i • r.X + j • r.P := by
    rw [← e,surface_apply,add_vecMulVec,add_vecMulVec,add_vecMulVec,
      smul_vecMulVec,smul_vecMulVec,smul_vecMulVec,smul_vecMulVec]
    simp [adjust_eq,X,P,r.g.ax,r.g.nx,r.g.ad,r.g.nd,r.g.ae,r.g.ne,r.pure.ap,r.pure.np,A,N]
    abel
  change r.readOut (r.surface r.y a) s.k = 0
  rw [m,map_add,map_smul,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
    LinearMap.smul_apply,r.read_X s.mem.1,show r.readOut r.P s.k = 0 from s.mem.2,
    smul_zero,smul_zero,add_zero]

def Ready : Prop := ∀ b, Small (s.K b)

def shift (M : Mat4) (m : vecMul r.y M = 0) : Split r where
  k := s.k - send r.F r.X M
  β := s.β
  mem := r.simult.sub_mem s.mem (r.real_sub ⟨_,m,rfl⟩)
  one := by rw [map_sub,s.one,s.kills _ ⟨_,m,rfl⟩,sub_zero]
  kills := s.kills
  rem x hx := by
    rw [smul_sub,← sub_add]
    exact r.realWords.add_mem (s.rem _ hx) (r.realWords.smul_mem _ ⟨_,m,rfl⟩)

theorem shift_eq (g : r.Covered) (M : Mat4) (m : vecMul r.y M = 0) (b : V) :
    (s.shift M m).K b = s.K b - colOuter (vecMul b M) := by
  apply LinearMap.ext
  intro a
  change r.decode (r.surface b a) (s.k - send r.F r.X M) =
    r.decode (r.surface b a) s.k - vecMulVec a (vecMul b M)
  rw [map_sub,r.decode_x _ (r.surface_off g _ _),r.surface_mul _ _ _ m]

end Split

theorem normalize (g : r.Covered) (d : finrank ℂ r.simult = 13)
    (more : finrank ℂ r.E < finrank ℂ r.pairSpace) (h : ∃ b, FreeAt r b) :
    ∃ s : Split r, s.Ready := by
  obtain ⟨s⟩ := split_exists d
  obtain ⟨U,e⟩ := extend_row s.K (free_general h) (fun _ => s.point g more)
  let M := U.toMatrix'.transpose
  have m (b) : vecMul b M = U b := by rw [← mulVec_transpose]; simp [M]
  have z : vecMul r.y M = 0 := by
    have v := e r.y
    rw [s.base] at v
    have f := compare (L := 0) (M := 0) (c := 1) (w := U r.y) v v (by simpa using v)
    simpa [m] using f
  refine ⟨s.shift M z,fun b => ?_⟩
  rw [s.shift_eq g,m]
  exact e b

end Rank41.Extra

#print axioms Rank41.Extra.normalize
