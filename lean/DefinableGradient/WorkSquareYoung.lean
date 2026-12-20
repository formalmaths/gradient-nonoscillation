module

public import DefinableGradient.WorkSquareRaw

/-! # Young's inequality and the lower bound with the work denominator -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Levels.WorkSquare
open Matrix OMinimal Formula Minimum NormalChart

/-- Lemma 3.28 (lem:work-square), all required tolerances with
𝔅 = 1 + 8B² and δ = (64B𝔅)⁻¹. -/
theorem tolerances {B : ℝ} (hb : 1 ≤ B) :
    let r := 1 + 8 * B ^ 2
    let δ := (64 * B * r)⁻¹
    1 ≤ 2 * r ∧ 0 < δ ∧ δ ≤ 1 / 2 ∧ 2 * B * δ ≤ 1 / 16 ∧ r * δ ≤ 1 / 8 := by
  intro r δ
  have hB := zero_lt_one.trans_le hb
  have hr : 1 ≤ r := le_add_of_nonneg_right (by positivity)
  have hp := zero_lt_one.trans_le hr
  have hd : 0 < δ := by unfold δ; positivity
  have he : 64 * B * r * δ = 1 := mul_inv_cancel₀ (by positivity)
  have h₁ := mul_le_mul_of_nonneg_right hr (show 0 ≤ B * δ by positivity)
  have h₂ := mul_le_mul_of_nonneg_right hb (show 0 ≤ r * δ by positivity)
  have h₃ := mul_le_mul_of_nonneg_right hb hd.le
  refine ⟨by linarith,hd,?_,?_,?_⟩ <;> linarith only [he,h₁,h₂,h₃]

/-- Lemma 3.28(iii) (lem:work-square, it:work-source), absorb the
δv term and keep the sharper estimates for Young's inequality. -/
theorem source {s v w δ : ℝ} (hs : 0 ≤ s) (hv : 0 ≤ v)
    (hd : δ ≤ 1 / 2) (h : |v - w| ≤ δ * (s + v)) :
    v ≤ 2 * w + 2 * δ * s ∧ w ≤ 2 * v + δ * s ∧ v ≤ 2 * w + s := by
  obtain ⟨hl,hr⟩ := abs_le.mp h
  have h₁ := mul_le_mul_of_nonneg_right hd hv
  have h₂ := mul_le_mul_of_nonneg_right hd hs
  exact ⟨by linarith,by linarith,by linarith⟩

/-- Lemma 3.28 (lem:work-square, eq:work-young), the two lower bounds
in order, with the nonnegative square for Young's inequality. -/
theorem young {s t w Q B δ : ℝ} (hs : 0 ≤ s) (hb : 0 ≤ B)
    (hd : 2 * B * δ ≤ 1 / 16) (ht : t ≤ 2 * w + 2 * δ * s)
    (hq : 7 * s ^ 2 / 16 - B * t * s ≤ Q) :
    3 * s ^ 2 / 8 - 2 * B * w * s ≤ Q ∧ s ^ 2 / 4 - 8 * B ^ 2 * w ^ 2 ≤ Q := by
  have hu := mul_le_mul_of_nonneg_right ht (mul_nonneg hb hs)
  have hv := mul_le_mul_of_nonneg_right hd (sq_nonneg s)
  have h : 3 * s ^ 2 / 8 - 2 * B * w * s ≤ Q := by linarith only [hq,hu,hv]
  exact ⟨h,by linarith only [h,sq_nonneg (s - 8 * B * w)]⟩

/-- Lemma 3.28(iv) (lem:work-square, eq:work-divided), keep the
factor μ throughout, including μ = 0. -/
theorem divided {s v w μ Q B δ : ℝ} (hs : 0 ≤ s) (hw : 0 ≤ w)
    (hm : w ≤ μ) (hu : μ ≤ s + w) (hv : w ≤ 2 * v + δ * s)
    (hd : (1 + 8 * B ^ 2) * δ ≤ 1 / 8)
    (hq : s ^ 2 / 4 - 8 * B ^ 2 * w ^ 2 ≤ Q) :
    μ * (s / 4 - (1 + 8 * B ^ 2) * w) ≤ Q ∧
    μ * (s / 8 - 2 * (1 + 8 * B ^ 2) * v) ≤ Q := by
  have hp := hw.trans hm
  have h₁ : (s - w) * μ ≤ s ^ 2 := by
    rcases le_total s w with h | h
    · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hp).trans (sq_nonneg _)
    · linarith only [mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr h),sq_nonneg w]
  have h₂ : μ * (s / 4 - (1 + 8 * B ^ 2) * w) ≤ Q := by
    linarith only [hq,h₁,mul_nonneg hp hw,mul_le_mul_of_nonneg_left hm
      (show 0 ≤ B ^ 2 * w by positivity)]
  refine ⟨h₂,le_trans (mul_le_mul_of_nonneg_left ?_ hp) h₂⟩
  linarith only [mul_le_mul_of_nonneg_left hv (show 0 ≤ 1 + 8 * B ^ 2 by positivity),
    mul_le_mul_of_nonneg_right hd hs]

#print axioms tolerances
#print axioms source
#print axioms young
#print axioms divided

end DefinableGradient.Levels.WorkSquare
