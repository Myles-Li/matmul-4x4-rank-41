import ExtnRoot

/-! # Decoder channels and the six-dimensional response space -/

noncomputable section
namespace Rank41.Extn
open Module Matrix Rank41.Incidence Radial Motion Pencil Filter
variable {n : ℕ} (r : Radial n)

def energy (b : V) : Words n →ₗ[ℂ] Channel := (r.readOut.comp (r.panel b)).flip

def field (b : V) : Words n →ₗ[ℂ] Channel := ((r.readOut.comp (r.surface b)).comp head).flip

theorem energy_apply (b : V) (w : Words n) (x : T) :
    energy r b w x = r.decode (r.panel b x) w := rfl

theorem field_apply (b : V) (w : Words n) (x : T) :
    field r b w x = r.decode (r.surface b x.1) w := rfl

def heat (b : V) : r.pairSpace →ₗ[ℂ] Sheet where
  toFun B := (energy r b).comp (r.shot b B)
  map_add' B C := by
    apply LinearMap.ext
    intro x
    change energy r b (send r.F (r.panel b x) (B.val+C.val)) = energy r b
      (send r.F (r.panel b x) B.val) + energy r b (send r.F (r.panel b x) C.val)
    rw [map_add,map_add]
  map_smul' c B := by
    apply LinearMap.ext
    intro x
    change energy r b (send r.F (r.panel b x) (c • B.val)) =
      c • energy r b (send r.F (r.panel b x) B.val)
    rw [map_smul,map_smul]

theorem heat_apply (b : V) (B : r.pairSpace) (x : T) :
    heat r b B x = energy r b (r.shot b B x) := rfl

theorem heat_swap (b : V) (B : r.pairSpace) (x y : T) :
    heat r b B x y = heat r b B y x := r.decode_exchange _ _ _

theorem heat_contract (b : V) (B : r.pairSpace) {Q : Quad}
    (m : Fits r b B Q) :
    contract Q (fun x y => heat r b B x y) = 0 := by
  change ∑ j, out r.F (r.scale (r.panel b (Q (bas.coord j)))
    (r.shot b B (bas j))) = 0
  rw [← map_sum]
  suffices h : ∑ j, r.scale (r.panel b (Q (bas.coord j)))
      (r.shot b B (bas j)) = 0 by rw [h,map_zero]
  funext i
  rw [Finset.sum_apply,Pi.zero_apply]
  let l := reads r b i
  have e : (∑ j, l (bas j) * l (Q (bas.coord j))) = l (Q l) := contract_mul Q l l
  calc
    _ = (∑ j, l (bas j) * l (Q (bas.coord j))) * (r.F.right i B.val / r.F.left i r.X) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      rw [scale_apply,shot_apply,send_apply]
      unfold l
      rw [reads_apply,reads_apply]
      ring
    _ = 0 := by
      rw [e]
      by_cases n : r.F.right i B.val = 0
      · rw [n,zero_div,mul_zero]
      rw [show l (Q l) = 0 from m i n,zero_mul]

variable {r} {b : V} {w : Words n}

theorem energy_eq (b : V) (h : w ∈ r.simult) : energy r b w = field r b w :=
  LinearMap.ext fun x => r.read_panel h b x

theorem energy_row (g : r.Covered) (b : V) (h : w ∈ r.realWords) :
    energy r b w = rowsAt head (r.lateral b w) := by
  obtain ⟨B,yB,rfl⟩ := r.in_real.mp h
  apply LinearMap.ext
  intro x
  rw [energy_apply,r.decode_x _ (r.panel_off g _ _),r.panel_mul _ _ _ yB]
  change vecMulVec x.1 (vecMul b B) = vecMulVec x.1 (vecMul b (r.splitWord (send r.F r.X B)))
  rw [r.splitWord_eq]

theorem energy_thin (g : r.Covered) (h : w ∈ r.thin b) : energy r b w = 0 := by
  rw [energy_row g b h.1,show r.lateral b w = 0 from h.2,map_zero]

theorem thin_energy (g : r.Covered) (i : Independent r b) (m : w ∈ r.simult)
    (z : energy r b w = 0) : w ∈ r.thin b := by
  have zero (a : V) : r.decode (r.surface b a) w = 0 := by
    rw [energy_eq _ m] at z
    exact LinearMap.congr_fun z (a,0,0)
  have s := r.signal_of (b := b) (w := w) (v := 0) (fun a => by rw [zero,vecMulVec_zero])
  have h : w ∈ r.realWords := i _ m (LinearMap.ext fun a => by
    rw [response_apply,zero,s,vecMulVec_zero,sub_self]; rfl)
  refine ⟨h,?_⟩
  rw [energy_row g b h] at z
  have q : vecMulVec unit0 (r.lateral b w) = 0 := LinearMap.congr_fun z (unit0,0,0)
  exact (vecMulVec_eq_zero.mp q).resolve_left (by simp [unit0])

theorem energy_size (g : r.Covered) (p : r.Normal b)
    {W : Submodule ℂ (Words n)} (s : r.thin b ≤ W) (d : finrank ℂ W ≤ 14) :
    finrank ℂ (W.map (energy r b)) ≤ 6 := by
  let L := (energy r b).domRestrict W
  have im : W.map (energy r b) = LinearMap.range L := by
    ext w
    exact ⟨by rintro ⟨x,hx,rfl⟩; exact ⟨⟨_,hx⟩,rfl⟩,
      by rintro ⟨x,rfl⟩; exact ⟨_,x.property,rfl⟩⟩
  have sub : r.thin b ≤ (LinearMap.ker L).map W.subtype :=
    fun w hw => ⟨⟨_,s hw⟩,energy_thin g hw,rfl⟩
  have t := Submodule.finrank_mono sub
  rw [Submodule.finrank_map_subtype_eq,r.dim_thin p.1] at t
  have a := LinearMap.finrank_range_add_finrank_ker (K := ℂ) (V := W) (V₂ := Channel) L
  rw [im]
  omega

structure Good (r : Radial n) (b : V) : Prop where
  cov : r.Covered
  normal : r.Normal b
  indep : Independent r b
  moving : r.Moving b
  dim : finrank ℂ r.simult ≤ 14
  two : 2 ≤ finrank ℂ (r.onPlane b)

namespace Good

def room (a : Good r b) : Room where
  τ := head
  onto v := ⟨(v,0,0),rfl⟩
  K := r.simult.map (energy r b)
  size := energy_size a.cov a.normal (le_trans inf_le_left r.real_sub) a.dim
  physical := by
    rintro _ ⟨u,rfl⟩
    obtain ⟨z,yz,bz⟩ := a.normal.1
    let B := vecMulVec z ((b ⬝ᵥ z)⁻¹ • u)
    have h : send r.F r.X B ∈ r.realWords :=
      ⟨_,by change vecMul r.y B = 0; unfold B; rw [vecMul_vecMulVec,yz,zero_smul],rfl⟩
    refine ⟨_,r.real_sub h,?_⟩
    rw [energy_row a.cov b h]
    change rowsAt head (vecMul b (r.splitWord (send r.F r.X B))) = rowsAt head u
    rw [r.splitWord_eq]
    unfold B
    rw [vecMul_vecMulVec,smul_inv_smul₀ bz]

theorem plays (a : Good r b) {B : r.pairSpace} (m : B ∈ r.onPlane b) :
    Plays a.room (heat r b B) := by
  refine ⟨?_,heat_swap r b B⟩
  rintro _ ⟨x,rfl⟩
  exact ⟨_,r.shot_simult a.cov m ⟨x,rfl⟩,rfl⟩

theorem ne (a : Good r b) {B : r.pairSpace} (m : B ∈ r.onPlane b) (h : B ≠ 0) :
    heat r b B ≠ 0 := by
  intro z
  apply r.no_physical a.cov a.dim a.moving a.two m h
  apply LinearMap.ext
  intro v
  have st := thin_energy a.cov a.indep (r.shot_simult a.cov m ⟨(v,0,0),rfl⟩)
    (by rw [← heat_apply,z]; rfl)
  have e := (Submodule.Quotient.mk_eq_zero _).mpr st.1
  change r.realWords.mkQ _ = 0 at e
  rw [r.shot_family] at e
  exact e

theorem root (a : Good r b) : ∃ B ∈ r.onPlane b, B ≠ 0 ∧ Nonempty (SquareOf (heat r b B)) := by
  obtain ⟨x,nx,q⟩ := find_square (R := a.room) (X := ↥(r.onPlane b)) ((heat r b).domRestrict (r.onPlane b))
    (fun x => a.plays x.property)
    (fun x h => Classical.byContradiction fun n => a.ne x.property (fun e => n (Subtype.ext e)) h) a.two
  exact ⟨_,x.property,fun e => nx (Subtype.ext e),q⟩

end Good
end Rank41.Extn

#print axioms Rank41.Extn.Good.root
