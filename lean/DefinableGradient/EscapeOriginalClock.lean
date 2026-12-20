module

public import DefinableGradient.EscapeOriginalFlow
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-! # The positive clock and its inverse -/

@[expose] public section
noncomputable section
open Set Filter Topology WithLp MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Examples.Escape
open Shear
local notation "act" => Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 2)

/-- Proposition 9.6 (prop:metric), eq:escape-clock. The increasing
parameter change on I = (1,∞), extended by the same formula. -/
def clock (t : ℝ) : ℝ := Real.log t / 2 + (t ^ 2 - 1) / 2 + (t ^ 4 - 1) / 8

/-- Proposition 9.6 (prop:metric), eq:escape-clock. The factored
derivative of the parameter change. -/
def speed (t : ℝ) : ℝ := (2 * t)⁻¹ * (1 + t ^ 2) ^ 2

#print axioms clock
#print axioms speed

/-- Proposition 9.6 (prop:metric), eq:escape-clock. Differentiate
the three summands and factor the positive derivative. -/
theorem clock_deriv {t : ℝ} (ht : t ∈ Ioi (0 : ℝ)) :
    HasDerivAt clock (speed t) t ∧
    speed t = (2 * t)⁻¹ + t + t ^ 3 / 2 ∧ 0 < speed t := by
  have hp : 0 < t := ht
  have hd := (((Real.hasDerivAt_log hp.ne').div_const 2).add
    (((hasDerivAt_pow 2 t).sub_const 1).div_const 2)).add
    (((hasDerivAt_pow 4 t).sub_const 1).div_const 8)
  have he : speed t = (2*t)⁻¹ + t + t^3 / 2 := by unfold speed; field_simp; ring
  refine ⟨?_,he,by unfold speed; positivity⟩
  rw [he]
  convert hd using 1
  · rfl
  norm_num
  ring

#print axioms clock_deriv

/-- Proposition 9.6 (prop:metric), eq:escape-clock. Continuous
differentiability and strict monotonicity by the mean value theorem. -/
theorem clock_regular :
    ContDiffOn ℝ 1 clock (Ioi 0) ∧ StrictMonoOn clock (Ioi 0) := by
  have hc : ContinuousOn speed (Ioi 0) := by
    unfold speed
    refine ContinuousOn.mul (ContinuousOn.inv₀ ?_ ?_) ?_
    · fun_prop
    · intro t ht
      exact (mul_pos (by norm_num) (show 0 < t from ht)).ne'
    · fun_prop
  have hd : ContDiffOn ℝ 1 clock (Ioi 0) := by
    refine (contDiffOn_one_iff_derivWithin isOpen_Ioi.uniqueDiffOn).mpr
      ⟨fun t ht ↦ (clock_deriv ht).1.differentiableAt.differentiableWithinAt,?_⟩
    exact hc.congr fun _ ht ↦ (clock_deriv ht).1.hasDerivWithinAt.derivWithin
      (isOpen_Ioi.uniqueDiffOn _ ht)
  refine ⟨hd,strictMonoOn_of_deriv_pos (convex_Ioi _) hd.continuousOn ?_⟩
  intro t ht
  obtain ⟨h,_,hp⟩ := clock_deriv (interior_subset ht)
  rwa [h.deriv]

#print axioms clock_regular

/-- Proposition 9.6 (prop:metric), it:positive. The value at one
is zero and the parameter tends to infinity. Apply the intermediate
value theorem on compact intervals to obtain the exact image. -/
theorem clock_bij :
    Tendsto clock (𝓝[>] 1) (𝓝 0) ∧ Tendsto clock atTop atTop ∧
    StrictMonoOn clock (Ioi 1) ∧ clock '' Ioi 1 = Ioi 0 := by
  have he : clock 1 = 0 := by simp [clock]
  obtain ⟨hc,hm⟩ := clock_regular
  have htop : Tendsto clock atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop (b+1)] with r hr hb
    have h4 : 1 ≤ r^4 := one_le_pow₀ hr
    unfold clock
    nlinarith [Real.log_nonneg hr,sq_nonneg (r-1)]
  refine ⟨?_,htop,hm.mono (Ioi_subset_Ioi zero_le_one),Subset.antisymm ?_ ?_⟩
  · rw [← he]
    exact (clock_deriv (show (1:ℝ) ∈ Ioi 0 from zero_lt_one)).1.continuousAt.continuousWithinAt
  · rintro _ ⟨t,ht,rfl⟩
    exact he.symm.trans_lt (hm zero_lt_one (zero_lt_one.trans ht) ht)
  intro b hb
  obtain ⟨t,ht,ht'⟩ := ((eventually_gt_atTop (1:ℝ)).and
    (htop.eventually (eventually_gt_atTop b))).exists
  have hs : Icc (1:ℝ) t ⊆ Ioi 0 := fun _ h ↦ zero_lt_one.trans_le h.1
  obtain ⟨r,hr,he'⟩ := intermediate_value_Icc ht.le (hc.continuousOn.mono hs)
    (show b ∈ Icc (clock 1) (clock t) from ⟨he.trans_le (le_of_lt hb),ht'.le⟩)
  exact ⟨r,(hm.lt_iff_lt zero_lt_one (hs hr)).mp (he.trans_lt
    (lt_of_lt_of_eq hb he'.symm)),he'⟩

#print axioms clock_bij


/-- Proposition 9.6 (prop:metric), eq:escape-reparam. The inverse
is continuous by strict monotonicity. Apply the one-variable inverse
function theorem and the continuity of the reciprocal speed. -/
theorem inverse_clock :
    ∃ σ : ℝ → ℝ, LeftInvOn σ clock (Ioi 1) ∧ MapsTo σ (Ioi 0) (Ioi 1) ∧
      σ '' Ioi 0 = Ioi 1 ∧ Tendsto σ atTop atTop ∧ ContDiffOn ℝ 1 σ (Ioi 0) ∧
      ∀ r ∈ Ioi (0 : ℝ), HasDerivAt σ (speed (σ r))⁻¹ r := by
  obtain ⟨_,_,hi,hK⟩ := clock_bij
  let σ := Function.invFunOn clock (Ioi 1)
  have hl : LeftInvOn σ clock (Ioi 1) := hi.injOn.leftInvOn_invFunOn
  have hs : StrictMonoOn σ (Ioi 0) := by
    rw [← hK]
    rintro _ ⟨t,ht,rfl⟩ _ ⟨u,hu,rfl⟩ htu
    rw [hl ht,hl hu]
    exact (hi.lt_iff_lt ht hu).mp htu
  have hm : MapsTo σ (Ioi 0) (Ioi 1) := by
    rw [← hK]
    rintro _ ⟨t,ht,rfl⟩
    rwa [hl ht]
  have him : σ '' Ioi 0 = Ioi 1 := by rw [← hK,hl.image_image]
  have hc : ∀ r ∈ Ioi (0 : ℝ), ContinuousAt σ r := by
    intro r hr
    apply hs.continuousAt_of_image_mem_nhds (isOpen_Ioi.mem_nhds hr)
    rw [him]
    exact isOpen_Ioi.mem_nhds (hm hr)
  have hm' := hm.mono_right (Ioi_subset_Ioi zero_le_one)
  have hd (r) (hr : r ∈ Ioi (0 : ℝ)) : HasDerivAt σ (speed (σ r))⁻¹ r := by
    obtain ⟨hd,_,hp⟩ := clock_deriv (hm' hr)
    apply HasDerivAt.of_local_left_inverse (hc r hr) hd hp.ne'
    filter_upwards [isOpen_Ioi.mem_nhds hr] with t ht
    rw [← hK] at ht
    obtain ⟨u,hu,rfl⟩ := ht
    rw [hl hu]
  refine ⟨σ,hl,hm,him,?_,?_,hd⟩
  · apply tendsto_atTop.mpr
    intro b
    let t := max b 1 + 1
    have ht : t ∈ Ioi (1 : ℝ) := lt_of_le_of_lt (le_max_right _ _) (lt_add_one _)
    have ht' : b ≤ t := (le_max_left _ _).trans (lt_add_one _).le
    have hr : clock t ∈ Ioi (0 : ℝ) := hK ▸ mem_image_of_mem clock ht
    filter_upwards [eventually_gt_atTop (clock t)] with u hu
    exact ht'.trans ((hl ht).symm.trans_le (hs.monotoneOn hr (lt_trans hr hu) hu.le))
  refine (contDiffOn_one_iff_derivWithin isOpen_Ioi.uniqueDiffOn).mpr
    ⟨fun r hr ↦ (hd r hr).differentiableAt.differentiableWithinAt,?_⟩
  have hsc : ContinuousOn σ (Ioi 0) := fun r hr ↦ (hc r hr).continuousWithinAt
  have hsp : ContinuousOn speed (Ioi 0) :=
    (clock_regular.1.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl).congr
      (fun _ ht ↦ (clock_deriv ht).1.deriv.symm)
  exact ((hsp.comp hsc hm').inv₀ (fun _ hr ↦ (clock_deriv (hm' hr)).2.2.ne')).congr
    (fun _ hr ↦ (hd _ hr).hasDerivWithinAt.derivWithin (isOpen_Ioi.uniqueDiffOn _ hr))

#print axioms inverse_clock

end DefinableGradient.Examples.Escape
