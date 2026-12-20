module

public import DefinableGradient.DecayAtEndpoint
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.TangentCone.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith

/-!
# A differential criterion for a connected zero set

Lemma 2.57 (nri:s2:criterion). The derivatives on the closed interval
are derivatives within that interval, including at its endpoints.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Filter Topology

namespace DefinableGradient.Time

variable {I : Set ℝ} {a b : ℝ}

/-- Lemma 2.57 (nri:s2:criterion). The interval Cauchy–Schwarz inequality against the constant
function 1. Integrate the square of the deviation scaled by the interval length. -/
theorem interval_cauchy_square (hab : a < b) (g : ℝ → ℝ) (hg : ContinuousOn g (Icc a b)) :
    (∫ x in a..b, g x) ^ 2 ≤ (b - a) * ∫ x in a..b, (g x) ^ 2 := by
  let d := b - a
  let A := ∫ x in a..b, g x
  have hd : 0 < d := sub_pos.mpr hab
  have hi : IntervalIntegrable g volume a b := hg.intervalIntegrable_of_Icc hab.le
  have hi₂ : IntervalIntegrable (fun x ↦ (g x) ^ 2) volume a b :=
    (hg.pow 2).intervalIntegrable_of_Icc hab.le
  have hineq := intervalIntegral.integral_mono_on hab.le
    (hi.const_mul (2 * d * A))
    ((hi₂.const_mul (d ^ 2)).add (intervalIntegrable_const (c := A ^ 2)))
    (fun t _ ↦ by nlinarith only [sq_nonneg (d * g t - A)])
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
    (hi₂.const_mul (d ^ 2)) intervalIntegrable_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, smul_eq_mul] at hineq
  apply le_of_mul_le_mul_left _ hd
  dsimp [d, A] at hineq ⊢
  linarith only [hineq]

/-- Lemma 2.57 (nri:s2:criterion). Fundamental theorem of calculus on a subinterval, with
derivatives within I. -/
theorem integral_derivWithin_interval {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [CompleteSpace Y] {f : ℝ → Y} (hf : ContDiffOn ℝ 1 f I)
    (hu : UniqueDiffOn ℝ I) (hab : a ≤ b) (hI : Icc a b ⊆ I) :
    (∫ x in a..b, derivWithin f I x) = f b - f a := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    (hf.continuousOn.mono hI) ?_
    (((hf.continuousOn_derivWithin hu le_rfl).mono hI).intervalIntegrable_of_Icc hab)
  intro x hx
  have hxI : I ∈ 𝓝 x := mem_of_superset (Icc_mem_nhds hx.1 hx.2) hI
  exact ((hf.differentiableOn one_ne_zero x (mem_of_mem_nhds hxI)).hasDerivWithinAt
    ).hasDerivAt hxI

variable {k : ℕ+} {u : ℝ → Point k} {w : ℝ → ℝ} {c L : ℝ}

/-- Lemma 2.57 (nri:s2:criterion). Equation nri:s2:cs as a pointwise bound on the interval. -/
theorem zero_endpoint_bound (hu : ContDiffOn ℝ 1 u I) (hd : UniqueDiffOn ℝ I)
    (hab : a < b) (hI : Icc a b ⊆ I) (hz : u a = 0 ∨ u b = 0) :
    ∀ t ∈ Icc a b, ‖u t‖ ^ 2 ≤ (b - a) * ∫ x in a..b, ‖derivWithin u I x‖ ^ 2 := by
  let g := derivWithin u I
  have hg : ContinuousOn g (Icc a b) := (hu.continuousOn_derivWithin hd le_rfl).mono hI
  have hsub (x y : ℝ) (hax : a ≤ x) (hxy : x ≤ y) (hyb : y ≤ b) :
      ‖u y - u x‖ ≤ ∫ s in a..b, ‖g s‖ := by
    rw [← integral_derivWithin_interval hu hd hxy ((Icc_subset_Icc hax hyb).trans hI)]
    refine (intervalIntegral.norm_integral_le_integral_norm hxy).trans ?_
    exact intervalIntegral.integral_mono_interval hax hxy hyb
      (Eventually.of_forall (fun x ↦ norm_nonneg (g x))) (hg.norm.intervalIntegrable_of_Icc hab.le)
  intro t ht
  have ht' : ‖u t‖ ≤ ∫ s in a..b, ‖g s‖ := by
    rcases hz with h | h
    · simpa only [h, sub_zero] using hsub a t le_rfl ht.1 ht.2
    · simpa only [h, zero_sub, norm_neg] using hsub t b ht.1 ht.2 le_rfl
  exact (pow_le_pow_left₀ (norm_nonneg _) ht' 2).trans
    (interval_cauchy_square hab (fun x ↦ ‖g x‖) hg.norm)

#print axioms interval_cauchy_square
#print axioms integral_derivWithin_interval
#print axioms zero_endpoint_bound


/-- Lemma 2.57 (nri:s2:criterion), equation nri:s2:endpoint-sign. -/
theorem endpoint_sign (hu : ContDiffOn ℝ 1 u I) (hw : ContDiffOn ℝ 1 w I)
    (hd : UniqueDiffOn ℝ I) (hL : 0 < L)
    (hder : ∀ t ∈ I, derivWithin w I t ≤ L * ‖u t‖ ^ 2 - c * ‖derivWithin u I t‖ ^ 2)
    (hab : a < b) (hI : Icc a b ⊆ I) (hsmall : b - a < Real.sqrt (c / L))
    (hz : u a = 0 ∨ u b = 0) (hnz : u a ≠ 0 ∨ u b ≠ 0) :
    w b - w a ≤ (L * (b - a) ^ 2 - c) * (∫ t in a..b, ‖derivWithin u I t‖ ^ 2) ∧
    (L * (b - a) ^ 2 - c) * (∫ t in a..b, ‖derivWithin u I t‖ ^ 2) < 0 := by
  let g := fun t ↦ ‖derivWithin u I t‖ ^ 2
  let M := ∫ t in a..b, g t
  have hbound := zero_endpoint_bound hu hd hab hI hz
  have hM : 0 < M := by
    have hm : 0 < (b - a) * M := by
      rcases hnz with ha | hb
      · exact lt_of_lt_of_le (pow_pos (norm_pos_iff.mpr ha) 2)
          (hbound a (left_mem_Icc.mpr hab.le))
      · exact lt_of_lt_of_le (pow_pos (norm_pos_iff.mpr hb) 2)
          (hbound b (right_mem_Icc.mpr hab.le))
    exact pos_of_mul_pos_right hm (sub_nonneg.mpr hab.le)
  have hneg : L * (b - a) ^ 2 - c < 0 := by
    rw [sub_neg, mul_comm]
    exact (lt_div_iff₀ hL).mp ((Real.lt_sqrt (sub_nonneg.mpr hab.le)).mp hsmall)
  refine ⟨?_, mul_neg_of_neg_of_pos hneg hM⟩
  have hi : IntervalIntegrable g volume a b :=
    (((hu.continuousOn_derivWithin hd le_rfl).mono hI).norm.pow 2).intervalIntegrable_of_Icc hab.le
  have hwi : IntervalIntegrable (derivWithin w I) volume a b :=
    ((hw.continuousOn_derivWithin hd le_rfl).mono hI).intervalIntegrable_of_Icc hab.le
  let m := L * ((b - a) * M)
  have hint : (∫ t in a..b, derivWithin w I t) ≤ ∫ t in a..b, m - c * g t := by
    apply intervalIntegral.integral_mono_on hab.le hwi
      (intervalIntegrable_const.sub (hi.const_mul c))
    intro t ht
    exact (hder t (hI ht)).trans
      (sub_le_sub (mul_le_mul_of_nonneg_left (hbound t ht) hL.le) le_rfl)
  rw [integral_derivWithin_interval hw hd hab.le hI,
    intervalIntegral.integral_sub intervalIntegrable_const (hi.const_mul c),
    intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul] at hint
  refine hint.trans_eq ?_
  change (b - a) * (L * ((b - a) * M)) - c * M = (L * (b - a) ^ 2 - c) * M
  ring

/-- Lemma 2.57 (nri:s2:criterion). Compactness of the relative zero set of a continuous function.
-/
theorem compact_zero_set {Y : Type*} [NormedAddCommGroup Y]
    {f : ℝ → Y} (hI : IsCompact I) (hf : ContinuousOn f I) :
    IsCompact {t ∈ I | f t = 0} := by
  obtain ⟨C, hc, he⟩ := continuousOn_iff_isClosed.mp hf {0} isClosed_singleton
  change IsCompact (I ∩ f ⁻¹' {0})
  rw [inter_comm, he]
  exact hI.inter_left hc

/-- Lemma 2.57 (nri:s2:criterion), first contact in equation nri:s2:upward.
When w crosses from negative to positive, the first zero has nonnegative derivative. -/
theorem first_upward_contact (hw : ContDiffOn ℝ 1 w I)
    (hab : a < b) (hI : Icc a b ⊆ I) (ha : w a < 0) (hb : 0 < w b) :
    ∃ τ ∈ Ioo a b, w τ = 0 ∧ 0 ≤ derivWithin w I τ := by
  have hcont := hw.continuousOn.mono hI
  obtain ⟨t, ht, hzt⟩ := intermediate_value_Icc hab.le hcont
    (show 0 ∈ Icc (w a) (w b) from ⟨ha.le, hb.le⟩)
  obtain ⟨τ, hτ⟩ := (compact_zero_set isCompact_Icc hcont).exists_isLeast ⟨t, ht, hzt⟩
  have hz := hτ.1.2
  have haτ : a < τ := hτ.1.1.1.lt_of_ne (fun e ↦ ha.ne (e.symm ▸ hz))
  have hτb : τ < b := hτ.1.1.2.lt_of_ne (fun e ↦ hb.ne' (e ▸ hz))
  have hneg (s : ℝ) (hs : s ∈ Ico a τ) : w s < 0 := by
    by_contra! hge
    have hsub := Icc_subset_Icc (le_refl a) (hs.2.trans hτb).le
    obtain ⟨v, hv, hvw⟩ := intermediate_value_Icc hs.1 (hcont.mono hsub)
      (show 0 ∈ Icc (w a) (w s) from ⟨ha.le, hge⟩)
    exact (hv.2.trans_lt hs.2).not_ge (hτ.2 ⟨hsub hv, hvw⟩)
  refine ⟨τ, ⟨haτ, hτb⟩, hz, ?_⟩
  have hder := (hw.differentiableOn one_ne_zero τ (hI hτ.1.1)).hasDerivWithinAt
  have hslope := hasDerivWithinAt_iff_tendsto_slope.mp
    (hder.mono ((Icc_subset_Icc le_rfl hτb.le).trans hI))
  rw [Icc_sdiff_right, nhdsWithin_Ico_eq_nhdsLT haτ] at hslope
  apply ge_of_tendsto hslope
  filter_upwards [Ico_mem_nhdsLT haτ] with s hs
  rw [slope_comm, slope_def_field, hz]
  exact div_nonneg (sub_nonneg.mpr (hneg s hs).le) (sub_nonneg.mpr hs.2.le)

#print axioms endpoint_sign
#print axioms compact_zero_set
#print axioms first_upward_contact


/-- Lemma 2.57 (nri:s2:criterion). -/
theorem connected_zero_set (hc : 0 < c) (hL : 0 < L)
    (hI : IsCompact I) (hconv : Convex ℝ I) (hint : (interior I).Nonempty)
    (hu : ContDiffOn ℝ 1 u I) (hw : ContDiffOn ℝ 1 w I)
    (Z : Set ℝ) (hZ : Z = {t ∈ I | u t = 0})
    (hder : ∀ t ∈ I, derivWithin w I t ≤ L * ‖u t‖ ^ 2 - c * ‖derivWithin u I t‖ ^ 2)
    (hzero : ∀ t ∈ Z, w t = 0)
    (hdown : ∀ t ∈ I \ Z, w t = 0 → derivWithin w I t < 0) : Convex ℝ Z := by
  have hcompact : IsCompact Z := hZ.symm ▸ compact_zero_set hI hu.continuousOn
  have hmem (t : ℝ) : t ∈ Z ↔ t ∈ I ∧ u t = 0 := by rw [hZ]; rfl
  have hd := uniqueDiffOn_convex hconv hint
  -- No pair of distinct zeros can enclose a gap.
  have nogap (a b : ℝ) (ha : a ∈ Z) (hb : b ∈ Z) (hab : a < b)
      (hgap : ∀ t ∈ Ioo a b, t ∉ Z) : False := by
    have hai := (hmem a).mp ha
    have hbi := (hmem b).mp hb
    have habI := hconv.ordConnected.out hai.1 hbi.1
    have hn (t : ℝ) (ht : t ∈ Ioo a b) : u t ≠ 0 :=
      fun h ↦ hgap t ht ((hmem t).mpr ⟨habI (Ioo_subset_Icc_self ht), h⟩)
    obtain ⟨δ, hδ, hmin⟩ := exists_between
      (lt_min (show (0 : ℝ) < (b - a) / 2 by linarith) (Real.sqrt_pos.mpr (div_pos hc hL)))
    obtain ⟨hhalf, hsmall⟩ := lt_min_iff.mp hmin
    have hl : a + δ ∈ Ioo a b := ⟨by linarith, by linarith⟩
    have hr : b - δ ∈ Ioo a b := ⟨by linarith, by linarith⟩
    have hleft := endpoint_sign hu hw hd hL hder hl.1 ((Icc_subset_Icc le_rfl hl.2.le).trans habI)
      (by linarith) (Or.inl hai.2) (Or.inr (hn _ hl))
    have hright := endpoint_sign hu hw hd hL hder hr.2 ((Icc_subset_Icc hr.1.le le_rfl).trans habI)
      (by linarith) (Or.inr hbi.2) (Or.inl (hn _ hr))
    have hlw : w (a + δ) < 0 := by linarith [hzero a ha]
    have hrw : 0 < w (b - δ) := by linarith [hzero b hb]
    obtain ⟨τ, hτ, hz, hup⟩ := first_upward_contact hw
      (show a + δ < b - δ by linarith) ((Icc_subset_Icc hl.1.le hr.2.le).trans habI) hlw hrw
    have hτ' : τ ∈ Ioo a b := ⟨hl.1.trans hτ.1, hτ.2.trans hr.2⟩
    exact hup.not_gt (hdown τ ⟨habI (Ioo_subset_Icc_self hτ'), hgap τ hτ'⟩ hz)
  -- A missing intermediate point gives a gap between consecutive extreme zeros.
  rw [convex_iff_ordConnected, ordConnected_iff]
  intro a ha b hb _ t ht
  by_contra htZ
  obtain ⟨α, hα⟩ := (hcompact.inter_right (isClosed_Icc (a := a) (b := t))).exists_isGreatest
    ⟨a, ha, le_rfl, ht.1⟩
  obtain ⟨β, hβ⟩ := (hcompact.inter_right (isClosed_Icc (a := t) (b := b))).exists_isLeast
    ⟨b, hb, ht.2, le_rfl⟩
  have hαt : α < t := hα.1.2.2.lt_of_ne (fun e ↦ htZ (e ▸ hα.1.1))
  have htβ : t < β := hβ.1.2.1.lt_of_ne (fun e ↦ htZ (e.symm ▸ hβ.1.1))
  apply nogap α β hα.1.1 hβ.1.1 (hαt.trans htβ)
  intro y hy hyZ
  rcases le_total y t with hyt | hty
  · exact hy.1.not_ge (hα.2 ⟨hyZ, hα.1.2.1.trans hy.1.le, hyt⟩)
  · exact hy.2.not_ge (hβ.2 ⟨hyZ, hty, hy.2.le.trans hβ.1.2.2⟩)

#print axioms connected_zero_set

end DefinableGradient.Time
