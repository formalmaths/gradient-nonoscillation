module

public import DefinableGradient.ReturnCentralComposition

/-! # Differentiating the defining identity of the root -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Return.Central
open Matrix OMinimal Formula Minimum NormalChart Time Levels Choice EnergyBands

open WithLp
variable {m k : ℕ} {P D : Set (Point m × ℝ)} {ρ γ : ℝ}
  {H χ : (Point m × ℝ) × ℝ → ℝ} {e μ : Point m × ℝ → ℝ}
  {E : Set (Point m)} {a : Point m → ℝ} {σ : Point m × ℝ → Point k}
local notation "A₀" => rootDomain P D ρ H e
local notation "T₀" => (Ioo (0 : ℝ) ρ)
variable {y : Point m} {R v : ℝ}
local notation "z₀" => ((y, R), v)
local notation "s₀" => χ ((y, R), v)
local notation "λ₀" => deriv (fun t ↦ H ((y, R), t)) (χ ((y, R), v))
local notation "π₀" => deriv (fun r ↦ H ((y, r), χ ((y, R), v))) R
local notation "D₀" => (fun x ↦ χ ((x, R), v))

/-- Lemma 6.4 (nri:central, eq:central-partials).
Evaluate the differential in one of the three coordinate directions. -/
theorem three_partials {f : (Point m × ℝ) × ℝ → ℝ}
    (hd : DifferentiableAt ℝ f z₀) :
    (∀ b, fderiv ℝ f z₀ ((b, 0), 0) = fderiv ℝ (fun x ↦ f ((x, R), v)) y b) ∧
    fderiv ℝ f z₀ ((0, 1), 0) = deriv (fun t ↦ f ((y, t), v)) R ∧
    fderiv ℝ f z₀ (0, 1) = deriv (fun t ↦ f ((y, R), t)) v := by
  refine ⟨fun b ↦ ?_, ?_, ?_⟩
  · let L := (ContinuousLinearMap.inl ℝ (Point m) ℝ)
    have he : HasFDerivAt (fun x ↦ (x, R)) L y :=
      (hasFDerivAt_id y).prodMk (hasFDerivAt_const R y)
    have h := hd.hasFDerivAt.comp y (he.prodMk (hasFDerivAt_const v y))
    exact (DFunLike.congr_fun h.fderiv b).symm
  · exact (hd.hasFDerivAt.comp_hasDerivAt R
      (((hasDerivAt_const R y).prodMk (hasDerivAt_id' R)).prodMk (hasDerivAt_const R v))).deriv.symm
  · exact (hd.hasFDerivAt.comp_hasDerivAt v
      ((hasDerivAt_const v (y, R)).prodMk (hasDerivAt_id' v))).deriv.symm

/-- Lemma 6.4 (nri:central, eq:central-implicit and eq:central-base).
Differentiate H(y, R, χ(y, R, v)) = e(y, v) in an arbitrary direction and
separate the term multiplied by the derivative of the implicit label. -/
theorem root_chain (hd : DifferentiableAt ℝ H ((y, R), s₀))
    (he : DifferentiableAt ℝ e (y, v)) (hc : DifferentiableAt ℝ χ z₀)
    (heq : (fun w ↦ H (w.1, χ w)) =ᶠ[𝓝 z₀] (fun w ↦ e (w.1.1, w.2)))
    (b : Point m) (r u : ℝ) :
    fderiv ℝ H ((y, R), s₀) ((b, r), 0) + λ₀ * fderiv ℝ χ z₀ ((b, r), u) =
      fderiv ℝ e (y, v) (b, u) := by
  have h₁ := hd.hasFDerivAt.comp z₀ ((hasFDerivAt_fst).prodMk hc.hasFDerivAt)
  let Q := ((ContinuousLinearMap.fst ℝ (Point m) ℝ).comp
    (ContinuousLinearMap.fst ℝ (Point m × ℝ) ℝ)).prod
      (ContinuousLinearMap.snd ℝ (Point m × ℝ) ℝ)
  have h₂ := he.hasFDerivAt.comp z₀ Q.hasFDerivAt
  have h := DFunLike.congr_fun (h₁.unique (h₂.congr_of_eventuallyEq heq)) ((b, r), u)
  let d := fderiv ℝ χ z₀ ((b, r), u)
  change fderiv ℝ H ((y, R), s₀) ((b, r), d) = fderiv ℝ e (y, v) (b, u) at h
  have hv : ((b, r), d) = ((b, r), 0) + d • ((0, 1) : (Point m × ℝ) × ℝ) := by simp
  rw [hv, map_add, map_smul, (three_partials hd).2.2, smul_eq_mul, mul_comm d] at h
  exact h

#print axioms three_partials
#print axioms root_chain

end DefinableGradient.Return.Central
