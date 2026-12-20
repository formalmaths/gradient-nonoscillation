module

public import DefinableGradient.Shear
public import DefinableGradient.Direction
public import DefinableGradient.MainStatements
public import DefinableGradient.Semialgebraic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
# Limits of the metric extension

Statements of the four propositions of §9. The predicates with suffix
`Statement` describe the conclusions for the given data. Paths and metric fields use
ambient representatives, with hypotheses restricted to the stated domains.
-/

@[expose] public section
noncomputable section
open Set Filter WithLp MeasureTheory Matrix
open scoped ContDiff Topology Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Examples

/-- Proposition 9.1 (`prop:smooth-crossings`), the planar point (x,y). -/
def pair (x y : ℝ) : Point 2 := toLp 2 ![x,y]

/-- Proposition 9.1 (`prop:smooth-crossings`). The inverse metric is
prescribed on a strip and the gradient equation only on the indicated tail. -/
def SmoothCrossingsStatement : Prop :=
  ∀ F : Point 2 → ℝ, (∀ w, F w = ‖w‖^2 / 2) →
  ∀ h c b : ℝ → ℝ, h 0 = 0 → c 0 = 0 → b 0 = 0 →
  (∀ x : ℝ, x ≠ 0 → h x = Real.exp (-(x^2)⁻¹) * Real.sin x⁻¹ ∧
    c x = x⁻¹ * h x ∧ b x = deriv h x - c x) →
  ∀ B : ℝ → Mat 2, (∀ x, B x = !![1 - b x * c x, b x; b x, 1]) →
  ∀ θ : ℝ → Point 2, (∀ t, θ t = pair (Real.exp (-t)) (h (Real.exp (-t)))) →
    (gradient F 0 = 0 ∧ HasFDerivAt (gradient F) (ContinuousLinearMap.id ℝ (Point 2)) 0 ∧
      F ⁻¹' Iic (F 0) = {0}) ∧
    (∀ f ∈ ({h,c,b} : Set (ℝ → ℝ)), ∀ j : ℕ+, ContDiff ℝ ∞ f ∧ iteratedDeriv j f 0 = 0) ∧
    (∃ δ ∈ Ioo (0 : ℝ) 1, ∃ M : Point 2 → Mat 2,
      let U := {w : Point 2 | w 0 ∈ Ioo (-δ) δ}
      ContDiffOn ℝ ∞ M U ∧ MetricValues U M ∧
      (∀ x ∈ Ioo (-δ) δ, ∀ y, (M (pair x y))⁻¹ = B x) ∧
      (∀ S : OMinimal, ¬S.DefMatrix U M) ∧
      ∀ t ∈ Ioi (-Real.log δ), HasDerivAt θ (-metricGradient M F (θ t)) t) ∧
    ContDiff ℝ ∞ θ ∧ Tendsto θ atTop (𝓝 0) ∧
    ∀ T : ℝ, ∃ t > T, θ t 1 = 0 ∧ deriv (fun r ↦ θ r 1) t ≠ 0

/-- Propositions 9.4–9.6, the point (x,y) of the product of the line with the plane. -/
def triple (x : ℝ) (y : Point 2) : Point 3 := toLp 2 ![x,y 0,y 1]

/-- Proposition 9.4(i) (`nri:holderexample`). Flatten a 3 by 3 matrix into nine coordinates. -/
def matrixCoords (A : Mat 3) : Point 9 :=
  toLp 2 (fun i ↦
    let p := (finProdFinEquiv (m := 3) (n := 3)).symm i
    A p.1 p.2)

/-- Propositions 9.4(vi) and 9.5(v) (`nri:holderexample`, `prop:flat-shear`).
The failure is asserted for all positive exponents. -/
def FailsAnnular (M : Point 3 → Mat 3) : Prop :=
  ∀ L ε β : ℝ, 0 < L → 0 < ε → 0 < β →
    ∃ p q : Point 3, 0 < 2 * ‖p-q‖ ∧ 2 * ‖p-q‖ ≤ ‖p‖ ∧ ‖p‖ < ε ∧
      L * ‖p‖ ^ (β - 1) * ‖p-q‖ < ‖M p - M q‖

/-- Proposition 9.4 (`nri:holderexample`). The full ten-part statement. -/
def HolderExampleStatement : Prop :=
  ∀ j e b h, Shear.ShearData j e b h →
  ∀ k : ℕ+, 2 ≤ k.val → ∀ α : ℝ, α = 1 - 1 / (k : ℝ) →
  ∀ F : Point 3 → ℝ, (∀ x y, F (triple x y) = (x^2 + (k : ℝ) * ‖y‖^2) / 2) →
  ∀ v : Point 3 → Point 2, v 0 = 0 →
  (∀ x y, triple x y ≠ 0 →
    v (triple x y) = (2 * x^(2*k.val-1) * (x^(2*k.val) + ‖y‖^2)⁻¹) •
      Matrix.toEuclideanLin j y) →
  ∀ M : Point 3 → Mat 3, M = b ∘ v →
  ∀ (a : ℝ → ℝ) (c : ℝ → Point 2) (θ : ℝ → Point 3),
  (∀ t ∈ Ioi (0 : ℝ), a t = Real.exp (-t) ∧ c t = Real.exp (-(k : ℝ) * t) • e (-t) ∧
      θ t = triple (a t) (c t)) →
    (Weight.Semialgebraic (m := 3) (n := 9) (E := univ)
      (fun w ↦ matrixCoords (M w.val)) ∧ AnalyticOnNhd ℝ M {w | w ≠ 0}) ∧
    MetricValues univ M ∧
    (∀ w, HasFDerivAt (gradient F)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 3) (diagonal ![1,(k : ℝ),(k : ℝ)])) w) ∧
    (∀ w, ‖w‖ ≤ 1 → ‖M w - 1‖ ≤ 2 * ‖w‖^(k.val - 1)) ∧
    (∀ R : ℝ, 1 ≤ R → ∃ L > (0 : ℝ), ∀ w z, max ‖w‖ ‖z‖ ≤ R →
      ‖M w - M z‖ ≤ L * ‖w-z‖^α) ∧
    FailsAnnular M ∧
    (∀ t ∈ Ioi (0 : ℝ), HasDerivAt θ (-metricGradient M F (θ t)) t) ∧
    Tendsto θ atTop (𝓝 0) ∧
    IntegrableOn (fun t ↦ ‖deriv (Time.unitMap ∘ θ) t‖) (Ioi (0 : ℝ)) ∧
    ∀ T ∈ Ioi (0 : ℝ), ∃ t > T, c t 0 = 0 ∧ deriv (fun r ↦ c r 0) t ≠ 0

/-- Proposition 9.5 (`prop:flat-shear`). The same metric must satisfy the Hölder
estimate for each exponent below one, with a possibly different constant. -/
def FlatShearStatement : Prop :=
  ∀ j e b h, Shear.ShearData j e b h →
  ∀ S : OMinimal, S.DefScalar (n := 1) univ (fun w ↦ Real.exp (w 0)) →
  ∀ F : Point 3 → ℝ, (∀ x y, F (triple x y) = x^4 / 4 + ‖y‖^2 / 2) →
  ∀ ρ : ℝ → ℝ, ρ 0 = 0 → (∀ x, x ≠ 0 → ρ x = Real.exp (-(x^2)⁻¹ / 2)) →
  ∀ v : Point 3 → Point 2, (∀ y, v (triple 0 y) = 0) →
  (∀ x y, x ≠ 0 → v (triple x y) =
    (2 * x⁻¹ * (ρ x)^2 * ((ρ x)^2 + ‖y‖^2)⁻¹) • Matrix.toEuclideanLin j y) →
  ∀ M : Point 3 → Mat 3, M = b ∘ v →
  ∀ (a : ℝ → ℝ) (c : ℝ → Point 2) (θ : ℝ → Point 3),
  (∀ t ∈ Ioi (0 : ℝ), a t = (1 + 2*t)^(-(1:ℝ)/2) ∧
    c t = ρ (a t) • e (Real.log (a t)) ∧ θ t = triple (a t) (c t)) →
    S.DefMatrix univ M ∧ MetricValues univ M ∧
    (∀ p : ℝ, 0 < p → Tendsto (fun w ↦ ‖w‖^(-p) * ‖M w - 1‖) (𝓝[≠] 0) (𝓝 0)) ∧
    (∀ α ∈ Ioo (0 : ℝ) 1, ∃ L > (0 : ℝ), ∀ w z, ‖M w - M z‖ ≤ L * ‖w-z‖^α) ∧
    FailsAnnular M ∧
    (∀ t ∈ Ioi (0 : ℝ), HasDerivAt θ (-metricGradient M F (θ t)) t) ∧
    Tendsto θ atTop (𝓝 0) ∧
    ∀ T ∈ Ioi (0 : ℝ), ∃ t > T, c t 0 = 0 ∧ deriv (fun r ↦ c r 0) t ≠ 0

/-- Proposition 9.6 (`prop:metric`), all ten claims about the escaping orbit. -/
def EscapeMetricStatement : Prop :=
  ∀ j e b h, Shear.ShearData j e b h →
  ∀ m : ℝ, 0 < m → ∀ k l : ℕ+, m ≤ (min (k.val + 1) (2*l.val - 1) : ℕ) →
  ∀ A : Mat 2, A = j - (k : ℝ) • (1 : Mat 2) →
  ∀ s : ℝ → ℝ, (∀ x, s x = Real.sqrt (1 + x^2)) →
  ∀ (d : Point 3 → ℝ) (v : Point 3 → Point 2),
  (∀ x y, d (triple x y) = (1 + x^2) * (1 + (1 + x^2)^k.val * ‖y‖^2)^l.val ∧
    v (triple x y) = ((2:ℝ)^l.val * x * (d (triple x y))⁻¹) • Matrix.toEuclideanLin A y) →
  ∀ M : Point 3 → Mat 3, M = b ∘ v →
  ∀ F G : Point 3 → ℝ, (∀ x y, F (triple x y) = -x ∧ G (triple x y) = (1 + x^2)⁻¹) →
  ∀ (c : ℝ → Point 2) (θ : ℝ → Point 3),
  (∀ t ∈ Ioi (1 : ℝ), c t = ((s t)^k.val)⁻¹ • e (Real.log (s t)) ∧ θ t = triple t (c t)) →
    (∃ P : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3) ℝ), ∀ w, 1 ≤ d w ∧
      (d w)^2 • M w = P.map (MvPolynomial.eval w.ofLp)) ∧
    AnalyticOnNhd ℝ M univ ∧
    (∃ Λ : ℝ, 1 ≤ Λ ∧ ∀ w ξ, M w = (M w)ᵀ ∧
      Λ⁻¹ * ‖ξ‖^2 ≤ ⟪ξ, Matrix.toEuclideanLin (M w) ξ⟫ ∧
      ⟪ξ, Matrix.toEuclideanLin (M w) ξ⟫ ≤ Λ * ‖ξ‖^2) ∧
    (∃ L > (0 : ℝ), ∀ w, 1 ≤ ‖w‖ →
      ‖M w - 1‖ ≤ L * ‖w‖^(-m) ∧ ‖fderiv ℝ M w‖ ≤ L * ‖w‖⁻¹) ∧
    (∀ x ∈ Ioi (1 : ℝ), 1 ≤ x * ‖fderiv ℝ M (triple x 0)‖) ∧
    (∀ t ∈ Ioi (1 : ℝ), HasDerivAt θ (-metricGradient M F (θ t)) t) ∧
    Tendsto (fun t ↦ ‖θ t‖) atTop atTop ∧
    IntegrableOn (fun t ↦ ‖deriv (Time.unitMap ∘ θ) t‖) (Ioi (1 : ℝ)) ∧
    (∀ T ∈ Ioi (1 : ℝ), ∃ t > T, c t 0 = 0 ∧ deriv (fun r ↦ c r 0) t ≠ 0) ∧
    ∃ ψ : ℝ → Point 3, ContDiffOn ℝ 1 ψ (Ioi 0) ∧ ψ '' Ioi 0 = θ '' Ioi 1 ∧
      Tendsto (G ∘ ψ) atTop (𝓝 0) ∧
      ∀ r ∈ Ioi (0 : ℝ), HasDerivAt ψ (-metricGradient M G (ψ r)) r

#print axioms pair
#print axioms SmoothCrossingsStatement
#print axioms triple
#print axioms matrixCoords
#print axioms FailsAnnular
#print axioms HolderExampleStatement
#print axioms FlatShearStatement
#print axioms EscapeMetricStatement

end DefinableGradient.Examples
