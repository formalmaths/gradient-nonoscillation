module

public import DefinableGradient.ClusterDifferential
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.Linarith

/-!
# The slope and speed estimates for Lemma 7.2

The level selection is only used on attained positive levels. After the
unary restriction this set is either empty or the whole smaller interval.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped RealInnerProductSpace
namespace DefinableGradient.Cluster
variable {n : ℕ+} {D : Set (Point n)} {G : Point n → ℝ}
  {ℓ b : ℝ} {σ : ℝ → Point n}

/-- Lemma 7.2 (lem:open-cluster), the chain rule in eq:cluster-slope on
an open interval of attained levels. -/
theorem level_derivative (ho : IsOpen D) (hf : ContDiffOn ℝ 1 G D)
    (hc : ContDiffOn ℝ 1 σ (Ioo 0 b))
    (he : ∀ u ∈ Ioo 0 b, G (σ u) = ℓ + u)
    {u : ℝ} (hu : u ∈ Ioo 0 b) (hm : σ u ∈ D) :
    1 = ⟪gradient G (σ u), deriv σ u⟫ := by
  have hd := (hf.differentiableOn one_ne_zero).differentiableAt (ho.mem_nhds hm)
  have hs := (hc.differentiableOn one_ne_zero).differentiableAt (isOpen_Ioo.mem_nhds hu)
  have hv : HasDerivAt (G ∘ σ) 1 u := by
    apply ((hasDerivAt_id' u).const_add ℓ).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds hu] with t ht
    exact he t ht
  exact hv.unique (hd.hasGradientAt.hasFDerivAt.comp_hasDerivAt u hs.hasDerivAt)

/-- Lemma 7.2 (lem:open-cluster), eq:cluster-slope. The derivative of the
selected level is one. Apply Cauchy–Schwarz and absorb the selection error. -/
theorem slope (ho : IsOpen D) (hf : ContDiffOn ℝ 1 G D)
    (hb : b ∈ Ioo (0 : ℝ) 1) (hm : MapsTo σ (Ioo 0 1) D)
    (hsel : ∀ u ∈ Ioo (0 : ℝ) 1, ∀ x ∈ D, G x = ℓ + u →
      G (σ u) = ℓ + u ∧ ‖gradient G (σ u)‖ < ‖gradient G x‖ + u)
    (ha : Disjoint (Ioo 0 b) {u ∈ Ioo 0 1 | ∃ x ∈ D, G x = ℓ + u} ∨
      Ioo 0 b ⊆ {u ∈ Ioo 0 1 | ∃ x ∈ D, G x = ℓ + u})
    (hc : ContDiffOn ℝ 1 σ (Ioo 0 b)) (hs : ∀ u ∈ Ioo 0 b, u * ‖deriv σ u‖ ≤ 1 / 2) :
    ∀ u ∈ Ioo 0 b, ∀ x ∈ D, G x = ℓ + u → 1 ≤ 2 * ‖gradient G x‖ * ‖deriv σ u‖ := by
  intro u hu x hx hxu
  have hu' : u ∈ Ioo (0 : ℝ) 1 := ⟨hu.1, hu.2.trans hb.2⟩
  rcases ha with ha | ha
  · exact (disjoint_left.mp ha hu ⟨hu', x, hx, hxu⟩).elim
  have he (v : ℝ) (hv : v ∈ Ioo 0 b) : G (σ v) = ℓ + v := by
    obtain ⟨hv', y, hy, hyv⟩ := ha hv
    exact (hsel v hv' y hy hyv).1
  have hbound : 1 ≤ ‖gradient G x‖ * ‖deriv σ u‖ + 1 / 2 := by
    calc
      1 = ⟪gradient G (σ u), deriv σ u⟫ := level_derivative ho hf hc he hu (hm hu')
      _ ≤ ‖gradient G (σ u)‖ * ‖deriv σ u‖ := real_inner_le_norm _ _
      _ ≤ (‖gradient G x‖ + u) * ‖deriv σ u‖ :=
        mul_le_mul_of_nonneg_right (hsel u hu' x hx hxu).2.le (norm_nonneg _)
      _ ≤ _ := by rw [add_mul]; exact add_le_add le_rfl (hs u hu)
  linarith only [hbound]

variable {K : ℝ} {θ : ℝ → Point n} {g : ℝ → ℝ} {t : ℝ}

/-- Lemma 7.2 (lem:open-cluster), eq:cluster-speed in the positive-gap case.
Multiply eq:cluster-slope by the speed, then use eq:cluster-angle. -/
theorem speed (hs : ∀ u ∈ Ioo 0 b, ∀ x ∈ D, G x = ℓ + u →
      1 ≤ 2 * ‖gradient G x‖ * ‖deriv σ u‖)
    (ht : θ t ∈ D) (hg : g t ∈ Ioo 0 b) (he : G (θ t) = ℓ + g t)
    (ha : ‖gradient G (θ t)‖ * ‖deriv θ t‖ ≤ K ^ 2 * (-deriv g t)) :
    ‖deriv θ t‖ ≤ 2 * K ^ 2 * ‖deriv σ (g t)‖ * (-deriv g t) := by
  calc
    ‖deriv θ t‖ = 1 * ‖deriv θ t‖ := (one_mul _).symm
    _ ≤ (2 * ‖gradient G (θ t)‖ * ‖deriv σ (g t)‖) * ‖deriv θ t‖ :=
      mul_le_mul_of_nonneg_right (hs _ hg _ ht he) (norm_nonneg _)
    _ = (2 * ‖deriv σ (g t)‖) * (‖gradient G (θ t)‖ * ‖deriv θ t‖) := by ring
    _ ≤ (2 * ‖deriv σ (g t)‖) * (K ^ 2 * (-deriv g t)) :=
      mul_le_mul_of_nonneg_left ha (by positivity)
    _ = _ := by ring

/-- Lemma 7.2 (lem:open-cluster), eq:cluster-speed on the whole interval
of relevant gaps. At gap zero the stationary trajectory has zero speed. -/
theorem speed_nonneg (hs : ∀ u ∈ Ioo 0 b, ∀ x ∈ D, G x = ℓ + u →
      1 ≤ 2 * ‖gradient G x‖ * ‖deriv σ u‖)
    (ht : θ t ∈ D) (hg : g t ∈ Ico 0 b) (he : G (θ t) = ℓ + g t)
    (ha : ‖gradient G (θ t)‖ * ‖deriv θ t‖ ≤ K ^ 2 * (-deriv g t))
    (hz : g t = 0 → deriv θ t = 0)
    {w : ℝ → ℝ} (hw : w 0 = 0) (hw' : ∀ u ∈ Ioo 0 b, w u = ‖deriv σ u‖) :
    ‖deriv θ t‖ ≤ 2 * K ^ 2 * w (g t) * (-deriv g t) := by
  rcases hg.1.eq_or_lt with h0 | hp
  · rw [hz h0.symm, ← h0, hw, mul_zero, zero_mul, norm_zero]
  · have hpos : g t ∈ Ioo 0 b := ⟨hp, hg.2⟩
    rw [hw' _ hpos]
    exact speed hs ht hpos he ha

#print axioms level_derivative
#print axioms slope
#print axioms speed
#print axioms speed_nonneg

end DefinableGradient.Cluster

