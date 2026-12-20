module

public import DefinableGradient.QuadraticSelectSets
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Compact annuli and the small selector witness -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace DefinableGradient.Barrier
open NormalChart

variable {m k : ℕ} {U : Set (Point m)} {D : Set (Point (m + k))}
  {width ε : Point m → ℝ} {H : Point (m + k) → ℝ} {p : Point (m + k) → Point k}
  {b : Point m}

/-- Lemma 2.55 (nri:s2:quadratic), nri:s2:annulus. Continuity of the
quotient on a nonempty compact annulus gives an attained finite maximum. -/
theorem annulus_max (hk : 0 < k) {r : ℝ} (hr : r ∈ Ioo 0 (width b))
    (hball : ∀ y : Point k, ‖y‖ ≤ width b → concatenate b y ∈ D)
    (hHC : ContinuousOn H D) (hpC : ContinuousOn p D) :
    ∃ z : Point k, ‖z‖ ∈ Icc r (width b) ∧
      ∀ y : Point k, ‖y‖ ∈ Icc r (width b) → quotient ε H p b y ≤ quotient ε H p b z := by
  let A := {y : Point k | ‖y‖ ∈ Icc r (width b)}
  have hclosed : IsClosed A := isClosed_Icc.preimage continuous_norm
  have hc : IsCompact A := (isCompact_closedBall (0 : Point k) (width b)).of_isClosed_subset
    hclosed (fun y hy ↦ by simpa only [Metric.mem_closedBall,dist_zero_right] using hy.2)
  let e := EuclideanSpace.basisFun (Fin k) ℝ ⟨0,hk⟩
  have he : ‖e‖ = 1 := (EuclideanSpace.basisFun (Fin k) ℝ).norm_eq_one _
  have hrn : ‖r • e‖ = r := by rw [norm_smul,Real.norm_of_nonneg hr.1.le,he,mul_one]
  have hne : A.Nonempty := ⟨r • e,by
    change ‖r • e‖ ∈ Icc r (width b)
    rw [hrn]
    exact ⟨le_rfl,hr.2.le⟩⟩
  have hcat : Continuous (fun y : Point k ↦ concatenate b y) :=
    (unpack m k).symm.continuous.comp (continuous_const.prodMk continuous_id)
  have hmap : MapsTo (concatenate b) A D := fun y hy ↦ hball y hy.2
  have hh := hHC.comp hcat.continuousOn hmap
  have hp := hpC.comp hcat.continuousOn hmap
  have hq : ContinuousOn (quotient ε H p b) A :=
    (hh.sub (continuousOn_const.mul (hp.norm.pow 2))).div (continuous_norm.continuousOn.pow 2)
      (fun y hy ↦ (sq_pos_of_pos (hr.1.trans_le hy.1)).ne')
  exact hc.exists_isMaxOn hne hq

/-- Lemma 2.55 (nri:s2:quadratic), nri:s2:small-witness. First bound the
outer annulus. A value exceeding that bound is inside a ball where the
continuity of H at the zero section gives the upper inequality. -/
theorem small_witness (hk : 0 < k) (hb : b ∈ bad U width ε H p) (hw : 0 < width b)
    (hball : ∀ y : Point k, ‖y‖ ≤ width b → concatenate b y ∈ D) (hHC : ContinuousOn H D)
    (hpC : ContinuousOn p D) (h0 : H (concatenate b 0) = 0) {γ : ℝ} (hγ : 0 < γ) :
    ∃ y : Point k, 0 < ‖y‖ ∧ ‖y‖ ≤ width b ∧
      ε b * ‖p (concatenate b y)‖ ^ 2 + ‖y‖ ^ 2 / γ ^ 2 < H (concatenate b y) ∧
      H (concatenate b y) < γ ^ 2 := by
  let B := {y : Point k | ‖y‖ ≤ width b}
  have hzero : (0 : Point k) ∈ B := by change ‖(0 : Point k)‖ ≤ _; simpa using hw.le
  have hcat : Continuous (fun y : Point k ↦ concatenate b y) :=
    (unpack m k).symm.continuous.comp (continuous_const.prodMk continuous_id)
  have hh := hHC.comp hcat.continuousOn (show MapsTo (concatenate b) B D from hball)
  obtain ⟨δ,hδ,ht⟩ := Metric.continuousWithinAt_iff.mp (hh 0 hzero) (γ ^ 2) (sq_pos_of_pos hγ)
  let r := min δ (width b / 2)
  have hr : r ∈ Ioo 0 (width b) := ⟨lt_min hδ (half_pos hw),(min_le_right _ _).trans_lt
    (half_lt_self hw)⟩
  obtain ⟨z,_,hmax⟩ := annulus_max (ε := ε) hk hr hball hHC hpC
  obtain ⟨y,hy,hyw,hyq⟩ := hb.2 (max (γ ^ 2)⁻¹ (quotient ε H p b z))
  have hlt : ‖y‖ < r := lt_of_not_ge fun hr' ↦ (not_lt_of_ge (hmax y ⟨hr',hyw⟩))
    ((le_max_right _ _).trans_lt hyq)
  have hsmall := ht (show y ∈ B from hyw)
    (show dist y 0 < δ by simpa only [dist_zero_right] using hlt.trans_le (min_le_left _ _))
  have hq := (lt_div_iff₀ (sq_pos_of_pos hy)).mp ((le_max_left _ _).trans_lt hyq)
  refine ⟨y,hy,hyw,?_,?_⟩
  · rw [div_eq_inv_mul]
    linarith
  · change dist (H (concatenate b y)) (H (concatenate b 0)) < γ ^ 2 at hsmall
    rw [h0,Real.dist_eq,sub_zero] at hsmall
    exact (le_abs_self _).trans_lt hsmall

/-- Lemma 2.55 (nri:s2:quadratic), nri:s2:selector-set. It is a closed
subset of the closed ball since the two fields are continuous there. -/
theorem selector_compact (hball : ∀ y : Point k, ‖y‖ ≤ width b → concatenate b y ∈ D)
    (hHC : ContinuousOn H D) (hpC : ContinuousOn p D) (s : ℝ) :
    IsCompact (selectorFiber width ε H p b s) := by
  let B := {y : Point k | ‖y‖ ≤ width b}
  have hclosed : IsClosed B := isClosed_le continuous_norm continuous_const
  have hcat : Continuous (fun y : Point k ↦ concatenate b y) :=
    (unpack m k).symm.continuous.comp (continuous_const.prodMk continuous_id)
  have hmap : MapsTo (concatenate b) B D := hball
  have hh := hHC.comp hcat.continuousOn hmap
  have hp := hpC.comp hcat.continuousOn hmap
  have heq := hclosed.isClosed_eq hh (g := fun _ ↦ s ^ 2) continuousOn_const
  have hle := hclosed.isClosed_le (continuousOn_const.mul (hp.norm.pow 2))
    (g := fun _ ↦ s ^ 2) continuousOn_const (f := fun y ↦ ε b * ‖p (concatenate b y)‖ ^ 2)
  apply (isCompact_closedBall (0 : Point k) (width b)).of_isClosed_subset
  · convert heq.inter hle using 1
    ext y
    exact ⟨fun h ↦ ⟨⟨h.1,h.2.1⟩,h.1,h.2.2⟩,fun h ↦ ⟨h.1.1,h.1.2,h.2.2⟩⟩
  · exact fun y hy ↦ by simpa only [Metric.mem_closedBall,dist_zero_right] using hy.1

#print axioms annulus_max
#print axioms small_witness
#print axioms selector_compact

end DefinableGradient.Barrier
