module

public import DefinableGradient.WorkPrimitivePayment

/-! # Variation controls the error on each cell of the midpoint mesh -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Levels.WorkPrimitive
open Matrix OMinimal Formula Minimum NormalChart

open intervalIntegral

/-- Lemma 3.29 (lem:work-primitive, eq:kernel-approx), the fundamental
theorem on the closed interval between two interior sample points. -/
theorem oscillation {g : ℝ → ℝ} {a b x z : ℝ} (hg : ContDiffOn ℝ 1 g (Ioo 0 1))
    (hi : IntervalIntegrable (fun v ↦ |deriv g v|) volume a b)
    (ha : 0 ≤ a) (hb : b ≤ 1) (hx : x ∈ Ioo a b) (hz : z ∈ Ioo a b) :
    |g x - g z| ≤ ∫ v in a..b, |deriv g v| := by
  have step (l h) (hl : l ∈ Ioo a b) (hh : h ∈ Ioo a b) (hle : l ≤ h) :
      |g h - g l| ≤ ∫ v in a..b, |deriv g v| := by
    have hs : uIcc l h ⊆ Ioo 0 1 := by
      rw [uIcc_of_le hle]
      exact Icc_subset_Ioo (ha.trans_lt hl.1) (hh.2.trans_le hb)
    have hd (v) (hv : v ∈ uIcc l h) : DifferentiableAt ℝ g v :=
      (hg.contDiffAt (isOpen_Ioo.mem_nhds (hs hv))).differentiableAt one_ne_zero
    rw [← integral_deriv_eq_sub hd
      ((hg.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl).mono hs).intervalIntegrable]
    exact (abs_integral_le_integral_abs hle).trans
      (integral_mono_interval hl.1.le hle hh.2.le (ae_of_all _ fun _ ↦ abs_nonneg _) hi)
  rcases le_total z x with h | h
  · exact step z x hz hx h
  · rw [abs_sub_comm]
    exact step x z hx hz h

/-- Lemma 3.29 (lem:work-primitive, eq:kernel-approx), a mesh cell
may be unused, truncated at s, or used in full. -/
theorem cell {g : ℝ → ℝ} {a b z : ℝ} (hg : ContDiffOn ℝ 1 g (Ioo 0 1))
    (hf : IntegrableOn g (Ioo 0 1))
    (hi : IntervalIntegrable (fun v ↦ |deriv g v|) volume a b)
    (ha : 0 ≤ a) (hb : b ≤ 1) (hz : z ∈ Ioo a b) (s : ℝ) :
    |(∫ v in min s a..min s b, g v) - g z * max 0 (min s b - a)| ≤
      (b - a) * ∫ v in a..b, |deriv g v| := by
  let C := ∫ v in a..b, |deriv g v|
  have hab := (hz.1.trans hz.2).le
  have hp : 0 ≤ C := integral_nonneg hab (fun _ _ ↦ abs_nonneg _)
  rcases le_total s a with h | h
  · rw [min_eq_left h,min_eq_left (h.trans hab),max_eq_left (sub_nonpos.mpr h),
      integral_same,mul_zero,sub_zero,abs_zero]
    exact mul_nonneg (sub_nonneg.mpr hab) hp
  have hle := le_min h hab
  have hf' : IntervalIntegrable g volume a (min s b) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hle).mpr
      (hf.mono_set (Ioo_subset_Ioo ha ((min_le_right _ _).trans hb)))
  have hc : IntervalIntegrable (fun _ ↦ g z) volume a (min s b) := intervalIntegrable_const
  have he : g z * (min s b - a) = ∫ _v in a..min s b, g z := by
    rw [intervalIntegral.integral_const,smul_eq_mul,mul_comm]
  rw [min_eq_right h,max_eq_right (sub_nonneg.mpr hle),he,← intervalIntegral.integral_sub hf' hc]
  refine (abs_integral_le_integral_abs hle).trans ?_
  have hsub := integral_mono_on_of_le_Ioo hle (hf'.sub hc).abs
    (intervalIntegrable_const (c := C)) fun x hx ↦
      oscillation hg hi ha hb ⟨hx.1,hx.2.trans_le (min_le_right s b)⟩ hz
  rw [intervalIntegral.integral_const,smul_eq_mul] at hsub
  exact hsub.trans (mul_le_mul_of_nonneg_right (sub_le_sub (min_le_right _ _) le_rfl) hp)

#print axioms oscillation
#print axioms cell

end DefinableGradient.Levels.WorkPrimitive
