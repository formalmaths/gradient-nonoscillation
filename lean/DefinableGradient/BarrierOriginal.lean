module

public import DefinableGradient.BarrierEnergy
public import DefinableGradient.BarrierLevelCutoff
public import DefinableGradient.BarrierCollar
public import DefinableGradient.BarrierCurve
public import DefinableGradient.AngularOriginal

/-! # A barrier at a zero normal -/

@[expose] public section
noncomputable section
open Set
namespace DefinableGradient.Barrier
open Generic

/-- Lemma 2.58 (nri:s2:barrier). Choose the base, the angular cutoff
and its Lipschitz minorant. On the final collar the crossing and energy
bounds give convexity of the normal zero set on every tested interval. -/
theorem barrier_original : BarrierStatement := by
  intro S m k U D G h V K hv hvc hvp hk hkc hkp
  obtain ⟨A,hAU,hoA,hdA,hsmall,H,R,hH,hR,hL,hs⟩ := energy_base h hv hvc hvp hk hkc hkp
  let L (b : Point m) := H b + 2 * (K b) ^ 2 + V b + 4 + 2 * K b
  let P := LevelRadius A D G (vertGrad G) R L
  have hball (b) (hb : b ∈ A) (y : Point k) (hy : ‖y‖ < R b) := ((hs b hb).1 y hy).1
  obtain ⟨E,hE,κ,hκ,hκc,hcut⟩ := level_cutoff angular_original h hoA hdA hR hL hball
    (fun b hb ↦ (hs b hb).2)
  obtain ⟨W,hW,q,ρ,_,hq,hdρ,hρ,hsel⟩ := select_crossing_collar (P := P) hE hκ hκc
    (@level_radius_test S m k A D G (vertGrad G) R L hR.1 hL.1 h.potential.2 h.fields.2.2.2)
    hcut
  have hA : Good S U A := ⟨hAU,hoA,hdA,Unary.dense_of_small_complement h.base.1 hsmall⟩
  have hWU := (hA.trans hE).trans hW
  have hWA := (hE.trans hW).sub
  let α := minorant E κ
  have hpos (b) (hb : b ∈ W) : 0 < α b :=
    (minorant_bounds hκc (fun z hz ↦ (hcut z hz).1.1) b (hW.sub hb)).1
  have hbound (b) (hb : b ∈ W) :=
    (level_radius_iff (hWA hb) (hball b (hWA hb)) (hpos b hb)).mp (hsel b hb).2.2.2
  refine ⟨W,hWU.sub,hW.op,hW.defSet,ρ,⟨hdρ,hρ,fun b hb ↦ (hbound b hb).1.1⟩,
    hWU.exceptional,?_⟩
  intro l u hlu B n I hB hn hD hBW hm
  apply barrier_curve h hWU.sub hW.op (hH.2.1.mono hWA) (fun b hb ↦ hH.2.2 b (hWA hb))
    (hvc.mono hWU.sub) (fun b hb ↦ hvp b (hWU.sub hb))
    (hkc.mono hWU.sub) (fun b hb ↦ hkp b (hWU.sub hb)) hq (fun b hb ↦ (hsel b hb).1)
    (fun b hb ↦ (hsel b hb).2.1) _ _ hlu B n hB hn hD hBW hm
  · intro b hb y hy
    exact ((hs b (hWA hb)).1 y (hy.trans (hbound b hb).1.2)).2
  · intro b hb y hy hyr hw
    have hqinv : q b = (α b)⁻¹ := (hsel b hb).2.2.1
    have he : G (concatenate b y) = -‖y‖ ^ 2 / α b := by
      rw [div_eq_mul_inv,← hqinv]
      linarith only [hw,mul_comm (q b) (‖y‖ ^ 2)]
    have hbnd := (hbound b hb).2 y hy hyr he
    rw [vertGrad_cat] at hbnd
    rw [hqinv,inv_pow]
    calc
      16 * L b * ((α b) ^ 2)⁻¹ * ‖y‖ ^ 2 =
          (16 * L b * ‖y‖ ^ 2) / (α b) ^ 2 := by ring
      _ ≤ _ := (div_le_iff₀ (sq_pos_of_pos (hpos b hb))).mpr hbnd

#print axioms barrier_original
end DefinableGradient.Barrier
