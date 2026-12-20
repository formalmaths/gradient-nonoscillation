module

public import DefinableGradient.WorkOrderCosts
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-! # Clipping moving labels and differentiating almost everywhere -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Levels.WorkOrder
open Matrix OMinimal Formula Minimum NormalChart

variable {s t δ x : ℝ} {ξ : ℝ → ℝ}

/-- Theorem 3.32 (nri:tilted:order, eq:work-clipped). The clipping
function χδ on labels, extended by the same formula. -/
def clip (δ v : ℝ) := max δ (min v (1 - δ))

/-- Theorem 3.32 (nri:tilted:order, eq:work-clipped).
Range, endpoint values, interior identity and Lipschitz bound. -/
theorem clip_data (hd : δ ∈ Ioo (0 : ℝ) (1 / 2)) :
    LipschitzWith 1 (clip δ) ∧ ∀ v, clip δ v ∈ Icc δ (1 - δ) ∧
    (v ≤ δ → clip δ v = δ) ∧ (1 - δ ≤ v → clip δ v = 1 - δ) ∧
    (v ∈ Ioo δ (1 - δ) → clip δ v = v) := by
  refine ⟨(LipschitzWith.id.min_const (1 - δ)).const_max δ,?_⟩
  have hh : δ ≤ 1 - δ := by linarith [hd.2]
  intro v
  exact ⟨⟨le_max_left _ _,max_le hh (min_le_right _ _)⟩,
    fun h ↦ max_eq_left ((min_le_left _ _).trans h),
    fun h ↦ by simp only [clip,min_eq_right h,max_eq_right hh],
    fun h ↦ by simp only [clip,min_eq_left h.2.le,max_eq_right h.1.le]⟩

/-- Theorem 3.32 (nri:tilted:order, eq:work-clipped).
Use the local mean value bound on active times and local constancy
outside them, then compactness of the closed time interval. -/
theorem clip_lipschitz (hd : δ ∈ Ioo (0 : ℝ) (1 / 2))
    (hc : ContinuousOn ξ (Icc s t))
    (ha : ∀ x ∈ Icc s t, ξ x ∈ Ioo 0 1 → ContDiffWithinAt ℝ 1 ξ (Icc s t) x) :
    ∃ K, LipschitzOnWith K (clip δ ∘ ξ) (Icc s t) := by
  obtain ⟨hL,hh⟩ := clip_data hd
  apply LocallyLipschitzOn.exists_lipschitzOnWith_of_compact isCompact_Icc
  intro y hy
  by_cases h : ξ y ∈ Ioo (0 : ℝ) 1
  · obtain ⟨K,U,hU,hu⟩ := (ha y hy h).exists_lipschitzOnWith (convex_Icc _ _)
    exact ⟨_,U,hU,hL.comp_lipschitzOnWith hu⟩
  have hconst : ∃ c : ℝ, ∀ᶠ z in 𝓝[Icc s t] y, clip δ (ξ z) = c := by
    by_cases hl : 0 < ξ y
    · have hb : 1 - δ < ξ y :=
        (sub_lt_self _ hd.1).trans_le (le_of_not_gt (fun h' ↦ h ⟨hl,h'⟩))
      refine ⟨1 - δ,?_⟩
      filter_upwards [(hc y hy) (lt_mem_nhds hb)] with z hz
      exact (hh _).2.2.1 (le_of_lt hz)
    · refine ⟨δ,?_⟩
      filter_upwards [(hc y hy) (gt_mem_nhds ((le_of_not_gt hl).trans_lt hd.1))] with z hz
      exact (hh _).2.1 (le_of_lt hz)
  obtain ⟨c,hc'⟩ := hconst
  refine ⟨1,{z | clip δ (ξ z) = c},hc',?_⟩
  intro z hz w hw
  simp only [mem_ofPred_eq] at hz hw
  simp [Function.comp_apply,hz,hw]

/-- Theorem 3.32 (nri:tilted:order, eq:work-derivative).
Rademacher and Fermat at both clipping thresholds, with the
ordinary derivative on the whole open time interval. -/
theorem clip_derivative (hd : δ ∈ Ioo (0 : ℝ) (1 / 2))
    (hc : ContinuousOn ξ (Icc s t))
    {K} (hL : LipschitzOnWith K (clip δ ∘ ξ) (Icc s t)) :
    ∀ᵐ x : ℝ, x ∈ Ioo s t → DifferentiableAt ℝ (clip δ ∘ ξ) x ∧
      (ξ x ∈ Ioo δ (1 - δ) → deriv (clip δ ∘ ξ) x = deriv ξ x) ∧
      (ξ x ∉ Ioo δ (1 - δ) → deriv (clip δ ∘ ξ) x = 0) := by
  have hh := (clip_data hd).2
  filter_upwards [hL.ae_differentiableWithinAt_of_mem] with x h hx
  have hn := Icc_mem_nhds hx.1 hx.2
  refine ⟨(h (Ioo_subset_Icc_self hx)).differentiableAt hn,?_,?_⟩
  · intro hi
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [(hc.continuousAt hn) (isOpen_Ioo.mem_nhds hi)] with z hz
    exact (hh _).2.2.2 hz
  · intro hi
    rcases le_or_gt (ξ x) δ with hl|hl
    · have hmin : IsLocalMin (clip δ ∘ ξ) x := Eventually.of_forall
        fun z ↦ ((hh _).2.1 hl).le.trans (hh _).1.1
      exact hmin.deriv_eq_zero
    · have hr : 1 - δ ≤ ξ x := le_of_not_gt fun h' ↦ hi ⟨hl,h'⟩
      have hmax : IsLocalMax (clip δ ∘ ξ) x := Eventually.of_forall
        fun z ↦ (hh _).1.2.trans ((hh _).2.2.1 hr).ge
      exact hmax.deriv_eq_zero

#print axioms clip
#print axioms clip_data
#print axioms clip_lipschitz
#print axioms clip_derivative

end DefinableGradient.Levels.WorkOrder
