module

public import DefinableGradient.OpenDomains

/-! # The bounded potential and its energy gap in Lemma 7.2 -/

@[expose] public section
noncomputable section
open Set
namespace DefinableGradient.Cluster
variable {n : ℕ} (F : Point n → ℝ)

/-- Lemma 7.2 (lem:open-cluster), eq:cluster-potential. -/
def H (x : Point n) := F x / Real.sqrt (1 + (F x) ^ 2)

/-- Lemma 7.2 (lem:open-cluster), derivative of the scalar compression. -/
def weight (x : Point n) := (Real.sqrt (1 + (F x) ^ 2))⁻¹ ^ 3

/-- Lemma 7.2 (lem:open-cluster), the infimum over the given trajectory. -/
def level (θ : ℝ → Point n) (J : Set ℝ) := sInf ((H F ∘ θ) '' J)

/-- Lemma 7.2 (lem:open-cluster), the gap g. -/
def gap (θ : ℝ → Point n) (J : Set ℝ) (t : ℝ) := H F (θ t) - level F θ J

/-- Lemma 7.2 (lem:open-cluster), the positive factor q. -/
def q (θ : ℝ → Point n) (ρ : ℝ → ℝ) (t : ℝ) := (ρ t)⁻¹ * weight F (θ t)

end DefinableGradient.Cluster
