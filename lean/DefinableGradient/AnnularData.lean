module

public import DefinableGradient.OpenDomains

/-! # The chart, potential, metric and time change of Proposition 7.3 -/

@[expose] public section
noncomputable section
open Set Filter Topology WithLp
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.AnnularEnd
variable {S : OMinimal} {n : ℕ+} {U : Set (Point n)} {M : Point n → Mat n}
  {J : Set ℝ} {θ : ℝ → Point n} {z : ℝ} (d : AnnularEnd S (n := n) U M J θ z)

/-- Proposition 7.3 (nri:annular), chart domain. -/
def W := {y : Point n | d.v = 1 ∨ y ≠ 0}

/-- Proposition 7.3 (nri:annular), the translated inverse chart. -/
def j (y : Point n) := d.p + d.φ y

/-- Proposition 7.3 (nri:annular), domain of the transformed equations. -/
def V := {y ∈ d.W | d.j y ∈ U}

/-- Proposition 7.3 (nri:annular), oriented potential on V. -/
def G (F : Point n → ℝ) (y : Point n) := z * F (d.j y)

/-- Proposition 7.3 (nri:annular), preimage under the restricted map. -/
def E (A : Set (Point n)) := d.V ∩ d.j ⁻¹' A

/-- Proposition 7.3 (nri:annular), trajectory in the chart. -/
def Y (r : ℝ) := d.φ (θ (z * r) - d.p)

/-- Proposition 7.3 (nri:annular), eq:end-metric. -/
def h (y : Point n) := (max 1 (2 * d.ε⁻¹ * ‖y‖))⁻¹ • y

/-- Proposition 7.3 (nri:annular), eq:end-metric, trace quotient. -/
def scale (y : Point n) := Matrix.trace (d.N (d.h y)) / Matrix.trace (M (d.j y))

/-- Proposition 7.3 (nri:annular), eq:end-field. -/
def field (y : Point n) := d.scale y • (d.Q y * M (d.j y) * d.Q y)

/-- Proposition 7.3 (nri:annular), time change in eq:end-speed. -/
def clock (r : ℝ) := ‖d.Y r‖ ^ (2 * (1 - d.v)) * d.scale (d.Y r)

/-- Proposition 7.3 (nri:annular), the open half-radius ball. -/
def small := Metric.ball (0 : Point n) (d.ε / 2)

/-- Proposition 7.3 (nri:annular), the open oriented tail. -/
def O := OrientedTail J z d.T

end DefinableGradient.AnnularEnd
