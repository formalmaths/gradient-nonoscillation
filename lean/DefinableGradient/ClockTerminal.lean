module

public import DefinableGradient.ClockTerminalAnnular
import Mathlib.Tactic.Linarith

/-! # The terminal conclusion along a nonstationary clock -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Observations.Clock
open Matrix AbsolutelyContinuousOnInterval

variable (C : Clock) {z : ℝ} {d b : ℝ} {τ : ℝ → ℝ} {y : ℝ → Point C.n}
local notation "J₀" => oriented C.I z
local notation "P₀" => Set.inter (oriented C.I z) (Ioi d)
local notation "K₀" => interior (τ '' P₀)
local notation "O₀" => Set.inter K₀ (Ioi (τ b))

/-- Corollary 8.2 (nri:clocks, eq:obs-terminal).
Obtain both terminal assertions in the case of an unattained energy
infimum by applying Proposition 7.3 to the lift and returning through τ. -/
theorem lifted_terminal (hz : z ∈ C.Z) (hd : d ∈ J₀ ∩ Ioi (C.T z)) (hb : b ∈ P₀)
    (hτ : ContinuousOn τ P₀) (hm : MonotoneOn τ P₀)
    (hsup : ∀ t ∈ P₀, ∃ s ∈ P₀, τ t < τ s)
    (hK : Convex ℝ K₀) (hτb : τ b ∈ K₀) (hx : ∀ r ∈ P₀, y (τ r) = turn C.θ z r)
    (hy : MapsTo y K₀ C.U)
    (hc : ContDiffOn ℝ 1 y K₀) (hder : ∀ u ∈ K₀, HasDerivAt y (z • C.X (y u)) u)
    (A : Set (Point C.n)) (ha : A ⊆ C.U) (hA : C.S.DefSet A) :
    EndZero J₀ (fun t ↦ ‖turn C.θ z t - C.p z‖ ^ C.v z) ∧
      ∃ a ∈ J₀, ∃ e : ℕ, (e = 0 ∨ e = 1) ∧
        ∀ t ∈ J₀ ∩ Ioi a, Blocks.hit (turn C.θ z) A t = e := by
  have hcof := C.clock_cofinal hz hb hτ hm hsup hτb
  have hcluster := C.lifted_cluster hz hd hb hcof hx
  have htail := C.lifted_annular hz hK hτb hy hc hder hcluster A ha hA
  obtain ⟨hlim, a, ha, e, he, hhit⟩ := C.terminal_transfer hb hcof hx htail
  exact ⟨hlim, a, ha.1, e, he, hhit⟩

#check @lifted_terminal

#print axioms lifted_terminal

end DefinableGradient.Observations.Clock
