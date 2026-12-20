module

public import DefinableGradient.QuadraticFieldSplit
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # Endpoint extension and the mean slope of the quadratic selector -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace DefinableGradient.Barrier

/-- Lemma 2.55 (nri:s2:selector-bounds), take the positive square root
of εq² ≤ s², retaining exactly the coefficient ε⁻¹ᐟ². -/
theorem norm_le_of_selector {ε s q : ℝ} (he : 0 < ε) (hs : 0 < s) (hq : 0 ≤ q)
    (h : ε * q ^ 2 ≤ s ^ 2) : q ≤ (Real.sqrt ε)⁻¹ * s := by
  rw [le_inv_mul_iff₀ (Real.sqrt_pos.mpr he)]
  apply (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg _) hq) hs.le).mp
  simpa only [mul_pow,Real.sq_sqrt he.le] using h

/-- Lemma 2.55 (nri:s2:mean-slope), extend the composite to zero
continuously and apply the mean value theorem on the entire closed interval
from zero to s. -/
theorem selector_mean_slope {g d : ℝ → ℝ} (hzero : Tendsto g (𝓝[>] 0) (𝓝 0))
    {η : ℝ} (hd : ∀ s ∈ Ioo 0 η, HasDerivAt g (d s) s) {s : ℝ} (hs : s ∈ Ioo 0 η) :
    ∃ τ ∈ Ioo 0 s, (s ^ 2)⁻¹ * |g s| = s⁻¹ * |d τ| ∧ s⁻¹ * |d τ| ≤ τ⁻¹ * |d τ| := by
  let F := fun t ↦ if t = 0 then 0 else g t
  have hF : F 0 = 0 := by simp [F]
  have hpos (t : ℝ) (ht : 0 < t) : F =ᶠ[𝓝 t] g := by
    filter_upwards [lt_mem_nhds ht] with z hz
    simp only [F,ite_eq_right hz.ne']
  have hcont : ContinuousOn F (Icc 0 s) := by
    intro x hx
    rcases hx.1.eq_or_lt with h | h
    · subst x
      have hh : ContinuousWithinAt F (Ioi 0) 0 := by
        rw [ContinuousWithinAt,hF]
        refine hzero.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with z hz
        simp only [F,ite_eq_right (show 0 < z from hz).ne']
      exact (continuousWithinAt_Ioi_iff_Ici.mp hh).mono Icc_subset_Ici_self
    · exact ((hd x ⟨h,hx.2.trans_lt hs.2⟩).congr_of_eventuallyEq (hpos x h)).continuousAt
        |>.continuousWithinAt
  obtain ⟨τ,hτ,hval⟩ := exists_hasDerivAt_eq_slope F d hs.1 hcont fun t ht ↦
    (hd t ⟨ht.1,ht.2.trans hs.2⟩).congr_of_eventuallyEq (hpos t ht.1)
  have he : d τ = g s / s := by simpa only [hF,F,ite_eq_right hs.1.ne',sub_zero] using hval
  refine ⟨τ,hτ,?_,mul_le_mul_of_nonneg_right (inv_anti₀ hτ.1 hτ.2.le) (abs_nonneg _)⟩
  rw [he,abs_div,abs_of_pos hs.1]
  ring

/-- Lemma 2.55 (nri:s2:mean-slope), the bound at τ∈(0,s) transfers
the small-slope limit to the rescaled value at s. -/
theorem quadratic_limit_of_slope {g d : ℝ → ℝ} (hzero : Tendsto g (𝓝[>] 0) (𝓝 0))
    (hd : ∀ᶠ s in 𝓝[>] (0 : ℝ), HasDerivAt g (d s) s)
    (hsmall : Tendsto (fun s : ℝ ↦ s⁻¹ * |d s|) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun s : ℝ ↦ (s ^ 2)⁻¹ * |g s|) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨η,hη,hh⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hd
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ,hδ,he⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (Metric.tendsto_nhds.mp hsmall ε hε)
  apply mem_nhdsGT_iff_exists_Ioo_subset.mpr
  refine ⟨min η δ,lt_min hη hδ,?_⟩
  intro s hs
  obtain ⟨τ,hτ,heq,hbound⟩ := selector_mean_slope hzero (fun _ h ↦ hh h)
    ⟨hs.1,hs.2.trans_le (min_le_left _ _)⟩
  have hlim := he (show τ ∈ Ioo 0 δ from ⟨hτ.1,hτ.2.trans (hs.2.trans_le (min_le_right _ _))⟩)
  change dist ((s ^ 2)⁻¹ * |g s|) 0 < ε
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity),heq]
  change dist (τ⁻¹ * |d τ|) 0 < ε at hlim
  apply hbound.trans_lt
  simpa only [Real.dist_eq,sub_zero,abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hτ.1.le)
    (abs_nonneg _))] using hlim

#print axioms norm_le_of_selector
#print axioms selector_mean_slope
#print axioms quadratic_limit_of_slope
end DefinableGradient.Barrier
