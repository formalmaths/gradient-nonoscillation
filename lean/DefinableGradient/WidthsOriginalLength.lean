module

public import DefinableGradient.WidthsOriginalSpeed
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! # The compact arc length formula for Definition 8.3 -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Observations.Widths
open Blocks

open intervalIntegral
variable {J O : Set ℝ} {a b c t s : ℝ} {k : ℕ+} {u : ℝ → Point k}
local notation "O₀" => Set.inter J (Ioi a)
local notation "H₀" => (fun r ↦ (‖u r‖ : EReal))

/-- Corollary 8.8 (nri:allwidths, eq:obs-length).
Use the fundamental theorem on each consecutive pair of sample times,
and telescope the integrals to bound the variation by integrated speed. -/
theorem variation_le (ho : IsOpen O) (hc : ContDiffOn ℝ 1 u O)
    (hts : t ≤ s) (hsub : Icc t s ⊆ O) :
    totalVariation (Icc t s) u ≤ ((∫ r in t..s, ‖deriv u r‖ : ℝ) : EReal) := by
  let P := fun x ↦ ∫ r in t..x, ‖deriv u r‖
  have hcont := hc.continuousOn_deriv_of_isOpen ho le_rfl
  have ht : t ∈ Icc t s := left_mem_Icc.mpr hts
  have hs : s ∈ Icc t s := right_mem_Icc.mpr hts
  have hi (x y : ℝ) (hx : x ∈ Icc t s) (hy : y ∈ Icc t s) :
      IntervalIntegrable (deriv u) volume x y :=
    (hcont.mono (uIcc_subset_Icc hx hy |>.trans hsub)).intervalIntegrable
  have hstep (x y : ℝ) (hx : x ∈ Icc t s) (hy : y ∈ Icc t s) (hxy : x ≤ y) :
      ‖u y - u x‖ ≤ P y - P x := by
    have hf (r : ℝ) (hr : r ∈ uIcc x y) : HasDerivAt u (deriv u r) r := by
      have hr' := hsub (uIcc_subset_Icc hx hy hr)
      exact ((hc.differentiableOn one_ne_zero r hr').differentiableAt
        (ho.mem_nhds hr')).hasDerivAt
    calc
      _ = ‖∫ r in x..y, deriv u r‖ := by rw [integral_eq_sub_of_hasDerivAt hf (hi x y hx hy)]
      _ ≤ ∫ r in x..y, ‖deriv u r‖ := norm_integral_le_integral_norm hxy
      _ = P y - P x := by
        apply eq_sub_of_add_eq'
        exact integral_add_adjacent_intervals (hi _ _ ht hx).norm (hi _ _ hx hy).norm
  have hm : MonotoneOn P (Icc t s) :=
    fun _ hx _ hy hxy ↦ sub_nonneg.mp ((norm_nonneg _).trans (hstep _ _ hx hy hxy))
  apply sSup_le
  rintro v (rfl | ⟨m, r, hr, hle, rfl⟩)
  · exact EReal.coe_nonneg.mpr (integral_nonneg hts (fun _ _ ↦ norm_nonneg _))
  · apply EReal.coe_le_coe
    have h₀ := hr 0 (Nat.zero_le _)
    have hₘ := hr m.val le_rfl
    calc
      _ ≤ ∑ i ∈ Finset.range m.val, (P (r (i + 1)) - P (r i)) := by
        apply Finset.sum_le_sum
        intro i hi
        have hi' := Finset.mem_range.mp hi
        exact hstep _ _ (hr i hi'.le) (hr _ hi') (hle i hi')
      _ = P (r m.val) - P (r 0) := Finset.sum_range_sub (fun i ↦ P (r i)) _
      _ ≤ P s - P t := sub_le_sub (hm hₘ hs hₘ.2) (hm ht h₀ h₀.1)
      _ = _ := by simp [P]

/-- Corollary 8.8 (nri:allwidths, eq:obs-length).
The arc length formula on a compact subinterval, with the nonnegative
integral and the variation expressed in the same extended number system. -/
theorem length_formula (ho : IsOpen O) (hc : ContDiffOn ℝ 1 u O)
    (hts : t ≤ s) (hsub : Icc t s ⊆ O) :
    (∫⁻ r in Icc t s, ENNReal.ofReal ‖deriv u r‖) = (totalVariation (Icc t s) u).toENNReal := by
  have hfi : IntegrableOn (fun r ↦ ‖deriv u r‖) (Icc t s) volume :=
    ((hc.continuousOn_deriv_of_isOpen ho le_rfl).norm.mono hsub).integrableOn_Icc
  have h := ofReal_integral_eq_lintegral_ofReal hfi
    (Eventually.of_forall fun _ ↦ norm_nonneg _)
  rw [← h, ← Measure.restrict_congr_set Ioc_ae_eq_Icc, ← integral_of_le hts]
  exact le_antisymm (speed_le ho hc hts hsub)
    (EReal.toENNReal_le_toENNReal (variation_le ho hc hts hsub))

/-- Corollary 8.8 (nri:allwidths, eq:obs-length).
Enlarging the time set preserves all admissible finite samples. -/
theorem variation_mono (h : O ⊆ J) : totalVariation O u ≤ totalVariation J u := by
  apply sSup_le_sSup
  rintro v (rfl | ⟨m, r, hr, hle, rfl⟩)
  · exact Or.inl rfl
  exact Or.inr ⟨m, r, fun i hi ↦ h (hr i hi), hle, rfl⟩

#print axioms variation_le
#print axioms length_formula
#print axioms variation_mono

end DefinableGradient.Observations.Widths
