module

public import DefinableGradient.CapRecoveryLabels
public import DefinableGradient.CapRecoverySpectral

/-! # Recovery of labels and limits of selected derivatives -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Bands
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open Polar
variable (B : Band) {y : Point (B.C.m + 1)} {r : ℝ}

/-- Lemma 5.6(ii) (lem:cap-limits, eq:cap-recover, eq:cap-coercive).
Decode every interior pair and state the spectral estimate in terms
of the compactified vector. -/
theorem cap_recover (t) (ht : t ∈ B.O ×ˢ Ioo 0 B.radius) :
    ‖B.h t‖ < 1 ∧ concatenate (B.V t) (B.P t) =
      (Real.sqrt (1 - ‖B.h t‖^2))⁻¹ • B.h t ∧
      (1 - ‖B.h t‖^2)⁻¹ * ‖B.h t‖^2 ≤ B.C.H * B.M t := by
  have hs := (B.selected t ht).2.2
  have hn : ‖B.h t‖ < 1 := hs.symm ▸ compact_lt _
  have he : concatenate (B.V t) (B.P t) = (Real.sqrt (1 - ‖B.h t‖^2))⁻¹ • B.h t := by
    have h : decode (B.h t) = concatenate (B.V t) (B.P t) := by
      rw [hs,decode_compactify]
    rwa [decode,ite_eq_left hn,eq_comm] at h
  have hp : 0 < 1 - ‖B.h t‖^2 := by nlinarith [norm_nonneg (B.h t)]
  have hc := band_spectral B t ht
  rw [he,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,inv_pow,Real.sq_sqrt hp.le] at hc
  exact ⟨hn,he,hc⟩

/-- Lemma 5.6(ii) (lem:cap-limits, eq:cap-blowup). At unit norm the
numerator tends to one and the positive denominator tends to zero.
Compare the ratio against every threshold H b. -/
theorem cap_blowup (hy : y ∈ B.O) (hr : r ∈ ({0,B.radius} : Set ℝ))
    (hn : ‖B.hEnd r y‖ = 1) :
    Tendsto B.M (𝓝[B.O ×ˢ Ioo 0 B.radius] (y, r)) atTop := by
  have hlim := (B.limits y hy r hr).1.snd_nhds.snd_nhds.norm.pow 2
  apply tendsto_atTop.2
  intro b
  have hd := ((tendsto_const_nhds (x := (1 : ℝ))).sub hlim).const_mul (B.C.H * b)
  have he := hd.eventually_lt hlim (by simp [hn])
  filter_upwards [self_mem_nhdsWithin,he] with t ht h
  obtain ⟨hu,_,hc⟩ := cap_recover B t ht
  have hp : 0 < 1 - ‖B.h t‖^2 := by nlinarith [norm_nonneg (B.h t)]
  rw [← div_eq_inv_mul] at hc
  have hb : B.C.H * b < ‖B.h t‖^2 / (1 - ‖B.h t‖^2) := (lt_div_iff₀ hp).mpr h
  exact le_of_mul_le_mul_left (hb.le.trans hc) (zero_lt_one.trans_le B.C.bounds.1)

/-- Lemma 5.6 (lem:cap-limits, it:cap-label-limit, it:cap-divergence,
it:cap-finite). The signed distance comparison and the spectral
argument, followed by continuity of decoding, cost and base gradient. -/
theorem recover_band_original : RecoveryStatement := by
  intro B y hy r hr
  refine ⟨cap_label_limit B hy hr,recover_bound B hy hr,cap_blowup B hy hr,?_⟩
  intro hn
  obtain ⟨hv,hp⟩ := recover_finite B hy hr hn
  refine ⟨hv.prodMk_nhds (hp.prodMk_nhds ?_),band_gradient B hy hr hv hp⟩
  rw [(B.trace r hr y hy).2.2]
  exact band_cost B hy hv hp

#print axioms cap_recover
#print axioms cap_blowup
#print axioms recover_band_original

end DefinableGradient.Bands
