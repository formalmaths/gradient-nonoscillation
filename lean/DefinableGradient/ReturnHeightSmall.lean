module

public import DefinableGradient.ReturnHeightChoice

/-! # Uniform tolerance in the comparison metric -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Return.Height
open Matrix OMinimal Formula Minimum NormalChart Time Levels Choice EnergyBands

open WithLp NormalChart.Rows
variable {C : Width} {q : ℕ} {W : Set (Point C.m)} {b τ l ρ H : ℝ}
  {φ : (Point C.m × ℝ) × ℝ → Point q} {O : Set (Point C.m × ℝ)} {i : Fin q}
local notation "T₀" => (Central.tripleSplit C.m)
local notation "P₀" => failures C W b τ l ρ φ i
local notation "A₀" => retained C W b τ l ρ φ i
local notation "R₀" => regular C W τ l ρ φ i
local notation "D₀" => (Set.prod (Set.prod W radialRange) (Ioo (0 : ℝ) ρ))
local notation "F₀" => (fun z : (Point C.m × ℝ) × ℝ ↦ row C φ i
  (Prod.fst (Prod.fst z)) (Prod.snd (Prod.fst z)) (Prod.snd z))

/-- Lemma 6.6 (nri:height, eq:height-metric).
A positive common tolerance for the four derivative terms. -/
theorem threshold (hτ : 0 < τ) (hl : 0 < l) (hH : 1 ≤ H) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ a d t p u : ℝ, d ≤ ε → a * t ≤ ε → a * p ≤ ε → a * u ≤ ε →
      τ/4 + Real.sqrt H * (τ/4 * d + a * t) +
        Real.sqrt H * a * (l⁻¹ * p + τ/4 * u) ≤ τ := by
  have hh := zero_lt_one.trans_le hH
  let K := Real.sqrt H * (τ/4 + 1 + l⁻¹ + τ/4)
  have hk : 0 < K := by unfold K; positivity
  let ε := (τ/2) / K
  have hε : 0 < ε := by unfold ε; positivity
  refine ⟨ε, hε, ?_⟩
  intro a d t p u hd ht hp hu
  have h₁ := mul_le_mul_of_nonneg_left hd (show 0 ≤ τ/4 by positivity)
  have h₂ := mul_le_mul_of_nonneg_left hp (inv_nonneg.mpr hl.le)
  have h₃ := mul_le_mul_of_nonneg_left hu (show 0 ≤ τ/4 by positivity)
  calc
    _ = τ/4 + Real.sqrt H * (τ/4 * d + a*t + l⁻¹ * (a*p) + τ/4 * (a*u)) := by ring
    _ ≤ τ/4 + Real.sqrt H * (τ/4 * ε + ε + l⁻¹ * ε + τ/4 * ε) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (add_le_add (add_le_add (add_le_add h₁ ht) h₂) h₃) (Real.sqrt_nonneg _))
    _ = τ/4 + K * ε := by unfold K; ring
    _ ≤ τ := by rw [show K * ε = τ/2 from mul_div_cancel₀ _ hk.ne']; linarith

/-- Lemma 6.6 (nri:height, eq:height-metric).
Pass the derivative estimate on a tuple to each scalar component. -/
theorem component_bound {m : ℕ} {f : Point m → Point 3} {x : Point m}
    (hd : DifferentiableAt ℝ f x) (j : Fin 3) :
    DifferentiableAt ℝ (fun u ↦ f u j) x ∧
      ‖fderiv ℝ (fun u ↦ f u j) x‖ ≤ ‖fderiv ℝ f x‖ := by
  let L := (EuclideanSpace.proj j : Point 3 →L[ℝ] ℝ)
  have h := L.hasFDerivAt.comp x hd.hasFDerivAt
  refine ⟨h.differentiableAt, ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) ?_⟩
  intro z
  change ‖fderiv ℝ (L ∘ f) x z‖ ≤ _
  rw [h.fderiv]
  exact (PiLp.norm_apply_le (fderiv ℝ f x z) j).trans ((fderiv ℝ f x).le_opNorm z)

#print axioms threshold
#print axioms component_bound

end DefinableGradient.Return.Height
