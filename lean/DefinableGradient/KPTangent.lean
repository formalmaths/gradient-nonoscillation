module

public import DefinableGradient.KPCells
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-! # The tangent differential in Kurdyka–Parusiński (1.1) -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped NNReal

namespace DefinableGradient.KP

variable {m : ℕ} {E : Set (Point m)} {f : Point m → ℝ}

/-- Lemma 2.37 (pre:cover), KP (1.1). Ambient linear forms agreeing on the
tangent cone give the same relative derivative. Along a sequence tending to
the base point, a subsequence of normalized secants converges in the closed
unit ball. Its limit is a tangent vector, so the rescaled error vanishes. -/
theorem hasFDerivWithinAt_of_eqOn_tangentCone {x : Point m} {D L : Point m →L[ℝ] ℝ}
    (hd : HasFDerivWithinAt f D E x) (he : EqOn D L (tangentConeAt ℝ E x)) :
    HasFDerivWithinAt f L E x := by
  apply hasFDerivWithinAt_iff_tendsto.mpr
  apply tendsto_of_subseq_tendsto
  intro y hy
  let d := fun n : ℕ ↦ y n - x
  let c := fun n : ℕ ↦ ‖d n‖⁻¹
  have hbound (n : ℕ) : c n • d n ∈ Metric.closedBall (0 : Point m) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul]
    by_cases h : d n = 0
    · simp [h]
    · rw [show c n = ‖d n‖⁻¹ from rfl, norm_inv, Real.norm_eq_abs, abs_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]
  obtain ⟨v, _, φ, hφ, hv⟩ := (isCompact_closedBall _ _).tendsto_subseq hbound
  refine ⟨φ, ?_⟩
  have hy' := tendsto_nhdsWithin_iff.mp (hy.comp hφ.tendsto_atTop)
  have h0 : Tendsto (d ∘ φ) atTop (𝓝 0) := by
    simpa only [sub_self, d, Function.comp_def] using hy'.1.sub (tendsto_const_nhds (x := x))
  have hE : ∀ᶠ n in atTop, x + (d ∘ φ) n ∈ E := by
    simpa only [Function.comp_def, d, add_sub_cancel] using hy'.2
  have hlim : Tendsto (fun n ↦ (c ∘ φ) n • (d ∘ φ) n) atTop (𝓝 v) := hv
  have htan := mem_tangentConeAt_of_seq atTop (c ∘ φ) (d ∘ φ) h0 hE hlim
  have h₁ := hd.lim h0 hE hlim
  have h₂ := (L.continuous.tendsto v).comp hlim
  rw [he htan] at h₁
  have h := (h₁.sub h₂).norm
  simpa only [Function.comp_def, c, d, add_sub_cancel, map_smul, ← smul_sub, norm_smul,
    norm_inv, Real.norm_eq_abs, abs_norm, sub_self, abs_zero] using h

/-- Lemma 2.37 (pre:cover), KP (1.1). A bound on the differential on the
linear span of the tangent cone is equivalent to the existence of an ambient
relative derivative with the same norm bound. Extend by orthogonal projection. -/
theorem height_iff_tangent {C : ℝ≥0} :
    Height C E f ↔ ContDiffOn ℝ 1 f E ∧
      ∀ x ∈ E, ∃ D : Point m →L[ℝ] ℝ, HasFDerivWithinAt f D E x ∧
        ∀ v ∈ Submodule.span ℝ (tangentConeAt ℝ E x), ‖D v‖ ≤ C * ‖v‖ := by
  constructor
  · rintro ⟨hc, hd⟩
    refine ⟨hc, fun x hx ↦ ?_⟩
    obtain ⟨D, hD, hb⟩ := hd x hx
    exact ⟨D, hD, fun v _ ↦ (D.le_opNorm v).trans
      (mul_le_mul_of_nonneg_right hb (norm_nonneg _))⟩
  · rintro ⟨hc, hd⟩
    refine ⟨hc, fun x hx ↦ ?_⟩
    obtain ⟨D, hD, hb⟩ := hd x hx
    let V := Submodule.span ℝ (tangentConeAt ℝ E x)
    refine ⟨D.comp V.starProjection, hasFDerivWithinAt_of_eqOn_tangentCone hD ?_, ?_⟩
    · intro v hv
      rw [ContinuousLinearMap.comp_apply, V.starProjection_eq_self_iff.mpr
        (Submodule.subset_span hv)]
    · apply ContinuousLinearMap.opNorm_le_bound _ C.coe_nonneg
      intro v
      exact (hb _ (V.starProjection_apply_mem v)).trans
        (mul_le_mul_of_nonneg_left (V.norm_starProjection_apply_le v) C.coe_nonneg)

#print axioms hasFDerivWithinAt_of_eqOn_tangentCone
#print axioms height_iff_tangent

end DefinableGradient.KP
