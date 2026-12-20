module

public import DefinableGradient.EscapeOriginalClock
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-! # The positive-potential parametrization -/

@[expose] public section
noncomputable section
open Set Filter Topology WithLp MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Examples.Escape
open Shear
local notation "act" => Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 2)

variable {k l : ℕ} {A : Mat 2} {s : ℝ → ℝ} {d : Point 3 → ℝ} {v : Point 3 → Point 2}
    {M : Point 3 → Mat 3}
variable {c : ℝ → Point 2} {θ : ℝ → Point 3} {F G : Point 3 → ℝ}

/-- Proposition 9.6 (prop:metric), eq:escape-reparam. Evaluate the
new potential, derivative and gradient at clock(t). -/
theorem reparam (hf : ∀ x y, F (triple x y) = -x)
    (hg : ∀ x y, G (triple x y) = (1 + x ^ 2)⁻¹)
    (ht : ∀ t ∈ Ioi (1 : ℝ), θ t = triple t (c t))
    (hc : ContDiffOn ℝ 1 θ (Ioi 1)) {σ : ℝ → ℝ}
    (hl : LeftInvOn σ clock (Ioi 1))
    (hd : ∀ r ∈ Ioi (0 : ℝ), HasDerivAt σ (speed (σ r))⁻¹ r)
    {t : ℝ} (h : t ∈ Ioi (1 : ℝ)) :
    let ψ := θ ∘ σ
    G (ψ (clock t)) = (1 + t ^ 2)⁻¹ ∧
      HasDerivAt ψ ((speed t)⁻¹ • deriv θ t) (clock t) ∧
      gradient G (θ t) = (speed t)⁻¹ • gradient F (θ t) := by
  intro ψ
  have hr : clock t ∈ Ioi (0 : ℝ) := by
    rw [← clock_bij.2.2.2]
    exact mem_image_of_mem _ h
  refine ⟨?_,?_,?_⟩
  · unfold ψ
    rw [Function.comp_apply,hl h,ht t h,hg]
  · have he := ((hc.differentiableOn one_ne_zero).differentiableAt
      (isOpen_Ioi.mem_nhds h)).hasDerivAt
    have h₁ : HasDerivAt θ (deriv θ t) (σ (clock t)) := by rwa [hl h]
    have h₂ : HasDerivAt σ (speed t)⁻¹ (clock t) := by
      simpa only [hl h] using hd _ hr
    exact h₁.scomp _ h₂
  rw [ht _ h]
  exact gradient_reparam hf hg (zero_lt_one.trans h) _

#print axioms reparam

/-- Proposition 9.6 (prop:metric), it:positive. Compose θ with
the inverse clock, use its full image and escape, and substitute the
gradient identity in the equation for the new time derivative. -/
theorem positive (hf : ∀ x y, F (triple x y) = -x)
    (hg : ∀ x y, G (triple x y) = (1 + x ^ 2)⁻¹)
    (ht : ∀ t ∈ Ioi (1 : ℝ), θ t = triple t (c t))
    (hc : ContDiffOn ℝ 1 θ (Ioi 1))
    (hflow : ∀ t ∈ Ioi (1 : ℝ), HasDerivAt θ (-metricGradient M F (θ t)) t) :
    ∃ ψ : ℝ → Point 3, ContDiffOn ℝ 1 ψ (Ioi 0) ∧ ψ '' Ioi 0 = θ '' Ioi 1 ∧
      Tendsto (G ∘ ψ) atTop (𝓝 0) ∧
      ∀ r ∈ Ioi (0 : ℝ), HasDerivAt ψ (-metricGradient M G (ψ r)) r := by
  obtain ⟨σ,hl,hm,him,hlim,hs,hd⟩ := inverse_clock
  let ψ := θ ∘ σ
  have hψ (t) (ht : t ∈ Ioi (1 : ℝ)) : ψ (clock t) = θ t := congrArg θ (hl ht)
  refine ⟨ψ,hc.comp hs hm,?_,?_,?_⟩
  · unfold ψ
    rw [image_comp,him]
  · have htend : Tendsto (fun r ↦ 1 + (σ r)^2) atTop atTop :=
      tendsto_atTop_mono (fun r ↦ by nlinarith [sq_nonneg (σ r - 1)]) hlim
    apply htend.inv_tendsto_atTop.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    have hr' : r ∈ clock '' Ioi 1 := by rw [clock_bij.2.2.2]; exact hr
    obtain ⟨t,ht',rfl⟩ := hr'
    rw [Pi.inv_apply,hl ht']
    exact (reparam hf hg ht hc hl hd ht').1.symm
  intro r hr
  rw [← clock_bij.2.2.2] at hr
  obtain ⟨t,ht',rfl⟩ := hr
  obtain ⟨_,hd',hg'⟩ := reparam hf hg ht hc hl hd ht'
  rw [hψ t ht',metricGradient,hg',map_smul,← smul_neg]
  rw [(hflow t ht').deriv] at hd'
  exact hd'

#print axioms positive

end DefinableGradient.Examples.Escape
