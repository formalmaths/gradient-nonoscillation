module

public import DefinableGradient.SliceLimit
import Mathlib.Tactic.Linarith

/-! # From the limiting lifted direction to clearance -/

@[expose] public section
noncomputable section
open Set Filter Topology WithLp
open scoped NNReal
namespace DefinableGradient
open Time Formula Minimum OMinimal
namespace SliceLimit
variable {S : OMinimal} {J : Set ℝ} {𝓓 : Set (Set ℝ)} {n j : ℕ}

variable {e : ℝ → Point 1} {w Δ : ℝ → Point n}

/-- Lemma 2.44 (lem:minimal-graph), eq:graph-lift and eq:graph-sign. The
limiting first component cannot vanish. -/
theorem first_ne (ht : IsTimeFilter J 𝓓) (hn : NoLimitingDirection 𝓓 J w)
    {K : ℝ} (_hk : 0 ≤ K) (hd : ∀ t, ‖Δ t‖ ≤ K * |e t 0|)
    {r : ℝ → ℝ} {a : ℝ} {v : Point n} (hu : a ^ 2 + ‖v‖ ^ 2 = 1)
    (hp : ∀ᶠ t in along ht, 0 < r t)
    (ha : Tendsto (fun t ↦ (r t)⁻¹ * e t 0) (along ht) (𝓝 a))
    (hv : Tendsto (fun t ↦ (r t)⁻¹ • (w t + Δ t)) (along ht) (𝓝 v)) : a ≠ 0 := by
  rintro rfl
  have hzero : Tendsto (fun t ↦ (r t)⁻¹ • Δ t) (along ht) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hq : Tendsto (fun t ↦ K * |(r t)⁻¹ * e t 0|) (along ht) (𝓝 0) := by
      simpa using ha.abs.const_mul K
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ ?_) hq
    rw [norm_smul, Real.norm_eq_abs, abs_mul, mul_left_comm K]
    exact mul_le_mul_of_nonneg_left (hd t) (abs_nonneg _)
  have hw : Tendsto (fun t ↦ (r t)⁻¹ • w t) (along ht) (𝓝 v) := by
    simpa only [smul_add, add_sub_cancel_right, sub_zero] using hv.sub hzero
  have h := must_zero ht hn hp hw
  simp [h] at hu

/-- Lemma 2.44 (lem:minimal-graph), the exceptional graph is avoided eventually. -/
theorem avoid (ht : IsTimeFilter J 𝓓) (hn : NoLimitingDirection 𝓓 J w)
    {K : ℝ} (hk : 0 ≤ K) (hd : ∀ t, ‖Δ t‖ ≤ K * |e t 0|)
    (hl : HasLimitingDirection 𝓓 J (fun t ↦ concatenate (e t) (w t + Δ t))) :
    ∀ᶠ t in along ht, e t 0 ≠ 0 := by
  obtain ⟨a, v, hu, hp, ha, hv⟩ := components ht hl
  have hne := first_ne ht hn hk hd hu hp ha hv
  filter_upwards [ha.eventually (isOpen_ne.mem_nhds hne)] with t ht'
  exact right_ne_zero_of_mul ht'

/-- Lemma 2.44 (lem:minimal-graph), eq:graph-quotient through the vanishing
ratio. Retain the positive normalization by ‖W‖ when applying Lemma 2.42. -/
theorem small (ht : IsTimeFilter J 𝓓) (hn : NoLimitingDirection 𝓓 J w)
    {K : ℝ} (hk : 0 ≤ K) (hd : ∀ t, ‖Δ t‖ ≤ K * |e t 0|)
    (hl : HasLimitingDirection 𝓓 J (fun t ↦ concatenate (e t) (w t + Δ t)))
    {c : Point n} (hc : Tendsto (fun t ↦ (e t 0)⁻¹ • Δ t) (along ht) (𝓝 c))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ t in along ht, ‖w t‖ < ε * |e t 0| := by
  let r := fun t ↦ ‖concatenate (e t) (w t + Δ t)‖
  obtain ⟨a, v, hu, hp, ha, hv⟩ := components ht hl
  have hne := first_ne ht hn hk hd hu hp ha hv
  have hen := avoid ht hn hk hd hl
  have hΔ : Tendsto (fun t ↦ (r t)⁻¹ • Δ t) (along ht) (𝓝 (a • c)) := by
    apply (ha.smul hc).congr'
    filter_upwards [hen] with t ht'
    rw [mul_smul, smul_inv_smul₀ ht']
  have hw : Tendsto (fun t ↦ (r t)⁻¹ • w t) (along ht) (𝓝 (v - a • c)) := by
    simpa only [r, smul_add, add_sub_cancel_right] using hv.sub hΔ
  rw [must_zero ht hn hp hw] at hw
  have hratio : Tendsto (fun t ↦ (e t 0)⁻¹ • w t) (along ht) (𝓝 0) := by
    have hh := (ha.inv₀ hne).smul hw
    rw [smul_zero] at hh
    apply hh.congr'
    filter_upwards [hp] with t ht'
    change ((r t)⁻¹ * e t 0)⁻¹ • (r t)⁻¹ • w t = _
    rw [← mul_smul, mul_inv_rev, mul_assoc, inv_mul_cancel₀ (inv_ne_zero ht'.ne'), mul_one]
  have hb := hratio.norm
  rw [norm_zero] at hb
  filter_upwards [hen, hb.eventually (gt_mem_nhds hε)] with t ht' hlt
  change ‖(e t 0)⁻¹ • w t‖ < ε at hlt
  rw [norm_smul, Real.norm_eq_abs, abs_inv, inv_mul_lt_iff₀ (abs_pos.mpr ht'), mul_comm] at hlt
  exact hlt

#print axioms first_ne
#print axioms avoid
#print axioms small
end SliceLimit
end DefinableGradient
