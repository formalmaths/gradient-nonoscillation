module

public import DefinableGradient.ClusterPrimitive
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic.Linarith

/-!
# Length of the selected unary curve in Lemma 7.2

Equation eq:cluster-length. The fundamental theorem gives the componentwise
bound on compact subintervals. Monotone convergence on the open interval
gives integrability up to the endpoints and preserves the bound.
-/

@[expose] public section
noncomputable section
open Set MeasureTheory intervalIntegral
namespace DefinableGradient.Cluster

/-- Lemma 7.2 (lem:open-cluster), monotone convergence for the nonnegative
integrands in eq:cluster-length. A directed countable family of intervals
with positive rational margins exhausts the open interval. -/
theorem extend_integral_bound {b M : ℝ} (hM : 0 ≤ M) {f : ℝ → ℝ}
    (hc : ContinuousOn f (Ioo 0 b)) (hn : ∀ u, 0 ≤ f u)
    (hi : ∀ s t, 0 < s → t < b → s ≤ t → (∫ u in s..t, f u) ≤ M) :
    IntegrableOn f (Ioo 0 b) ∧ (∫ u in Ioo 0 b, f u) ≤ M := by
  let Q := {q : ℚ // 0 < (q : ℝ)}
  let D := fun q : Q ↦ Ioc (q.val : ℝ) (b - q.val)
  have he : Ioo 0 b = ⋃ q, D q := by
    ext t
    constructor
    · intro ht
      obtain ⟨q, hq, hqt⟩ := exists_rat_btwn (lt_min ht.1 (sub_pos.mpr ht.2))
      obtain ⟨h₁, h₂⟩ := lt_min_iff.mp hqt
      exact mem_iUnion.mpr ⟨⟨q, hq⟩, h₁, by change t ≤ b - (q : ℝ); linarith⟩
    · intro ht
      obtain ⟨q, hq⟩ := mem_iUnion.mp ht
      exact ⟨q.property.trans hq.1, hq.2.trans_lt (sub_lt_self _ q.property)⟩
  have hd : Directed (· ⊆ ·) D := by
    intro q r
    rcases le_total (q.val : ℝ) r.val with h | h
    · exact ⟨q, Subset.rfl, Ioc_subset_Ioc h (sub_le_sub_left h _)⟩
    · exact ⟨r, Ioc_subset_Ioc h (sub_le_sub_left h _), Subset.rfl⟩
  have hb : (∫⁻ u in Ioo 0 b, ENNReal.ofReal (f u)) ≤ ENNReal.ofReal M := by
    rw [he, setLIntegral_iUnion_of_directed _ hd]
    apply iSup_le
    intro q
    have ht := sub_lt_self b q.property
    rcases le_total (q.val : ℝ) (b - q.val) with h | h
    · have hi' : IntegrableOn f (D q) :=
        ((hc.mono (Icc_subset_Ioo q.property ht)).integrableOn_Icc).mono_set Ioc_subset_Icc_self
      have hm := hi _ _ q.property ht h
      rw [integral_of_le h] at hm
      rw [← ofReal_integral_eq_lintegral_ofReal hi' (ae_of_all _ hn)]
      exact ENNReal.ofReal_le_ofReal hm
    · simp [D, Ioc_eq_empty_of_le h]
  have hm := hc.aestronglyMeasurable (μ := volume) measurableSet_Ioo
  have hp : 0 ≤ᵐ[volume.restrict (Ioo 0 b)] f := ae_of_all _ hn
  refine ⟨⟨hm, (hasFiniteIntegral_iff_ofReal hp).mpr (hb.trans_lt ENNReal.ofReal_lt_top)⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hp hm]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hb).trans_eq (ENNReal.toReal_ofReal hM)

/-- Lemma 7.2 (lem:open-cluster), recover an orientation of absolute value
one from a common sign representation, including a constant coordinate. -/
theorem choose_orientation {f : ℝ → ℝ} {c : ℝ} {D : Set ℝ}
    (hc : ∀ u ∈ D, c * f u = |f u|) :
    ∃ e : ℝ, |e| = 1 ∧ ∀ u ∈ D, e * f u = |f u| := by
  by_cases h : ∃ u ∈ D, f u ≠ 0
  · obtain ⟨u, hu, hn⟩ := h
    have he := congrArg abs (hc u hu)
    rw [abs_mul, abs_abs] at he
    exact ⟨c, mul_right_cancel₀ (abs_ne_zero.mpr hn) (he.trans (one_mul _).symm), hc⟩
  · push Not at h
    exact ⟨1, abs_one, fun u hu ↦ by simp [h u hu]⟩

/-- Lemma 7.2 (lem:open-cluster), the integral of each coordinate speed
in eq:cluster-length is bounded by the diameter $2R$. -/
theorem coordinate_length {n : ℕ+} {b R : ℝ} (hR : 0 < R) {p : Point n}
    {σ : ℝ → Point n} (hc : ContDiffOn ℝ 1 σ (Ioo 0 b))
    (hσ : MapsTo σ (Ioo 0 b) (Metric.ball p R))
    (i : Fin n) {c : ℝ} (hs : ∀ u ∈ Ioo 0 b, c * deriv σ u i = |deriv σ u i|) :
    IntegrableOn (fun u ↦ |deriv σ u i|) (Ioo 0 b) ∧
      (∫ u in Ioo 0 b, |deriv σ u i|) ≤ 2 * R := by
  have hax : ContinuousOn (fun u ↦ |deriv σ u i|) (Ioo 0 b) :=
    ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).comp_continuousOn
      (hc.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl)).abs
  obtain ⟨e, he, heq⟩ := choose_orientation (f := fun u ↦ deriv σ u i) hs
  refine extend_integral_bound (by positivity) hax (fun _ ↦ abs_nonneg _) ?_
  intro s t hs' ht hst
  have hsub : Icc s t ⊆ Ioo 0 b := Icc_subset_Ioo hs' ht
  have hu : uIcc s t ⊆ Ioo 0 b := by rwa [uIcc_of_le hst]
  have hder (u : ℝ) (hu' : u ∈ uIcc s t) :
      HasDerivAt (fun x ↦ e * σ x i) |deriv σ u i| u := by
    have h := hu hu'
    rw [← heq u h]
    exact (coord_derivative ((hc.differentiableOn one_ne_zero u h).differentiableAt
      (isOpen_Ioo.mem_nhds h)) i).const_mul e
  have hrad (u : ℝ) (hu' : u ∈ Icc s t) : ‖σ u - p‖ < R := by
    rw [← dist_eq_norm]
    exact Metric.mem_ball.mp (hσ (hsub hu'))
  rw [integral_eq_sub_of_hasDerivAt hder (hax.mono hu).intervalIntegrable, ← mul_sub]
  calc
    _ ≤ |e * (σ t i - σ s i)| := le_abs_self _
    _ = ‖(σ t - σ s) i‖ := by rw [abs_mul, he, one_mul, Real.norm_eq_abs, PiLp.sub_apply]
    _ ≤ ‖σ t - σ s‖ := PiLp.norm_apply_le _ _
    _ ≤ ‖σ t - p‖ + ‖σ s - p‖ := by
      simpa only [dist_eq_norm] using dist_triangle_right (σ t) (σ s) p
    _ ≤ 2 * R := by linarith [hrad s (left_mem_Icc.mpr hst), hrad t (right_mem_Icc.mpr hst)]

#print axioms extend_integral_bound
#print axioms choose_orientation
#print axioms coordinate_length

/-- Lemma 7.2 (lem:open-cluster), eq:cluster-length. Integrate the speed
bound by the sum of coordinate speeds and add the $n$ diameter bounds.
The values of $w$ at endpoints do not affect the integrals. -/
theorem cluster_length {n : ℕ+} {b R : ℝ} (hb : 0 < b) (hR : 0 < R) {p : Point n}
    {σ : ℝ → Point n} {c : Fin n → ℝ} (hc : ContDiffOn ℝ 1 σ (Ioo 0 b))
    (hσ : MapsTo σ (Ioo 0 b) (Metric.ball p R))
    (hs : ∀ i, ∀ u ∈ Ioo 0 b, c i * deriv σ u i = |deriv σ u i|)
    {w : ℝ → ℝ} (hw : ∀ u ∈ Ioo 0 b, w u = ‖deriv σ u‖) :
    IntervalIntegrable w volume 0 b ∧
      (∫ u in (0 : ℝ)..b, w u) ≤ ∑ i, ∫ u in (0 : ℝ)..b, |deriv σ u i| ∧
      (∑ i, ∫ u in (0 : ℝ)..b, |deriv σ u i|) ≤ 2 * (n.val : ℝ) * R := by
  let f : Fin n → ℝ → ℝ := fun i u ↦ |deriv σ u i|
  have hi (i : Fin n) (_ : i ∈ Finset.univ) :
      Integrable (f i) (volume.restrict (Ioo 0 b)) :=
    (coordinate_length hR hc hσ i (hs i)).1
  have hsum := integrable_finsetSum Finset.univ hi
  have hle (u : ℝ) (hu : u ∈ Ioo 0 b) : w u ≤ ∑ i, f i u := by
    rw [hw u hu]
    exact norm_le_abs_sum _
  have hcont : ContinuousOn w (Ioo 0 b) :=
    (hc.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl).norm.congr (fun u hu ↦ hw u hu)
  have hwi : IntegrableOn w (Ioo 0 b) := by
    apply hsum.mono' (hcont.aestronglyMeasurable measurableSet_Ioo)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    rw [hw u hu, Real.norm_of_nonneg (norm_nonneg _)]
    exact norm_le_abs_sum _
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioo_of_le (f := w) hb.le).mpr hwi, ?_⟩
  simp only [integral_of_le hb.le, integral_Ioc_eq_integral_Ioo]
  constructor
  · exact (setIntegral_mono_on hwi hsum measurableSet_Ioo hle).trans_eq
      (MeasureTheory.integral_finsetSum _ hi)
  · calc
      _ ≤ ∑ _ : Fin n, 2 * R := Finset.sum_le_sum fun i _ ↦
        (coordinate_length hR hc hσ i (hs i)).2
      _ = 2 * (n.val : ℝ) * R := by simp only [Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]; ring

#print axioms cluster_length

/-- Lemma 7.2 (lem:open-cluster), the distance bound primitive in
eq:cluster-distance. This version uses the integral of the speed, with
$w(0)=0$, and the integrability from eq:cluster-length. -/
theorem integral_primitive {n : ℕ+} (K : ℝ) {b R : ℝ} (hb : 0 < b)
    (hR : 0 < R) {p : Point n} {σ : ℝ → Point n} {c : Fin n → ℝ}
    (hc : ContDiffOn ℝ 1 σ (Ioo 0 b)) (hσ : MapsTo σ (Ioo 0 b) (Metric.ball p R))
    (hs : ∀ i, ∀ u ∈ Ioo 0 b, c i * deriv σ u i = |deriv σ u i|) :
    ∃ B : ℝ → ℝ, ContinuousOn B (Ico 0 b) ∧ B 0 = 0 ∧ (∀ u ∈ Ico 0 b, 0 ≤ B u) ∧
      ∀ u ∈ Ioo 0 b, DifferentiableAt ℝ B u ∧ 2 * K^2 * ‖deriv σ u‖ ≤ deriv B u := by
  let w := fun u : ℝ ↦ if u = 0 then 0 else ‖deriv σ u‖
  let B := fun t : ℝ ↦ 2 * K^2 * ∫ u in (0 : ℝ)..t, w u
  have hw : ∀ u ∈ Ioo 0 b, w u = ‖deriv σ u‖ := fun _ hu ↦ ite_eq_right hu.1.ne'
  have hpos (u : ℝ) : 0 ≤ w u := by unfold w; split <;> positivity
  have hwi := (cluster_length hb hR hc hσ hs hw).1
  have hcont : ContinuousOn w (Ioo 0 b) :=
    (hc.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl).norm.congr (fun u hu ↦ hw u hu)
  refine ⟨B, ?_, by simp [B], ?_, ?_⟩
  · have h := continuousOn_primitive_interval' hwi left_mem_uIcc
    rw [uIcc_of_le hb.le] at h
    exact continuousOn_const.mul (h.mono Ico_subset_Icc_self)
  · intro u hu
    exact mul_nonneg (by positivity) (integral_nonneg_of_forall hu.1 hpos)
  · intro u hu
    have hsub : uIcc 0 u ⊆ uIcc 0 b := by
      rw [uIcc_of_le hu.1.le, uIcc_of_le hb.le]
      exact Icc_subset_Icc le_rfl hu.2.le
    have hd := (integral_hasDerivAt_right (hwi.mono_set hsub)
      (hcont.stronglyMeasurableAtFilter isOpen_Ioo _ hu)
      (hcont.continuousAt (isOpen_Ioo.mem_nhds hu))).const_mul (2 * K^2)
    rw [hw u hu] at hd
    exact ⟨hd.differentiableAt, hd.deriv.symm.le⟩

#print axioms integral_primitive

end DefinableGradient.Cluster
