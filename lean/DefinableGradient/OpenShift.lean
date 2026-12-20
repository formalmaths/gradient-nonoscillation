module

public import DefinableGradient.ClusterDifferential
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add

/-!
# Translation and the inverse time change in Lemma 7.1

The positive derivative of the scalar compression appears in both the
gradient of the new potential and the derivative of the inverse clock.
-/

@[expose] public section
noncomputable section
open Set
namespace DefinableGradient.OpenTime
variable {n : ℕ+} {U : Set (Point n)} {F : Point n → ℝ}
  {θ : ℝ → Point n} {J : Set ℝ} {ρ : ℝ → ℝ}

/-- Lemma 7.1 (lem:open-limit), continuity and positivity of the weight
along the trajectory, for the integral defining the new time. -/
theorem weight_data (hf : ContDiffOn ℝ 1 F U)
    (hθ : ContinuousOn θ J) (hm : MapsTo θ J U) :
    ContinuousOn (Cluster.weight F ∘ θ) J ∧ ∀ t ∈ J, 0 < Cluster.weight F (θ t) := by
  have hs : ContinuousOn (fun t ↦ 1 + F (θ t) ^ 2) J :=
    continuousOn_const.add ((hf.continuousOn.comp hθ hm).pow 2)
  have hp (t : ℝ) : 0 < Real.sqrt (1 + F (θ t) ^ 2) := by positivity
  exact ⟨(hs.sqrt.inv₀ (fun t _ ↦ (hp t).ne')).pow 3, fun _ _ ↦ Cluster.weight_pos _ _⟩

/-- Lemma 7.1 (lem:open-limit), eq:open-gradient. Translation has identity
derivative, and compression multiplies the gradient by a positive scalar. -/
theorem shift_gradient (ho : IsOpen U) (hf : ContDiffOn ℝ 1 F U) {p x : Point n}
    (hx : p + x ∈ U) :
    gradient (fun z ↦ Cluster.H F (p + z)) x =
      Cluster.weight F (p + x) • gradient F (p + x) := by
  have hd := (hf.differentiableOn one_ne_zero).differentiableAt (ho.mem_nhds hx)
  have hH := ((Cluster.regular F hf).differentiableOn one_ne_zero).differentiableAt
    (ho.mem_nhds hx)
  rw [← Cluster.H_gradient hd]
  apply HasGradientAt.gradient
  exact hH.hasGradientAt.hasFDerivAt.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).const_add p)

/-- Lemma 7.1 (lem:open-limit), eq:open-flow. The parameter u corresponds
to the old time t under the given inverse clock. The translated trajectory
has unit-clock negative metric gradient for the compressed potential. -/
theorem shift_flow (ho : IsOpen U) (hf : ContDiffOn ℝ 1 F U)
    {p : Point n} {ε : ℝ} {M N : Point n → Mat n}
    (he : EqOn M N (U ∩ Metric.ball p ε)) {t u : ℝ} {inv : ℝ → ℝ}
    (ht : θ t ∈ U ∩ Metric.ball p ε) (hr : 0 < ρ t)
    (hd : HasDerivAt θ ((-ρ t) • metricGradient M F (θ t)) t)
    (hi : inv u = t)
    (hinv : HasDerivAt inv ((ρ t)⁻¹ * Cluster.weight F (θ t)) u) :
    HasDerivAt (fun s ↦ θ (inv s) - p)
      (-metricGradient (fun z ↦ N (p + z)) (fun z ↦ Cluster.H F (p + z)) (θ (inv u) - p)) u := by
  subst t
  have hp : p + (θ (inv u) - p) = θ (inv u) := add_sub_cancel _ _
  have hg := shift_gradient ho hf (p := p) (x := θ (inv u) - p) (by rw [hp]; exact ht.1)
  apply ((hd.scomp u hinv).sub_const p).congr_deriv
  simp only [metricGradient]
  rw [hg, hp, he ht, map_smul, smul_smul, mul_neg, mul_comm (ρ (inv u))⁻¹,
    mul_assoc, inv_mul_cancel₀ hr.ne', mul_one, neg_smul]

#print axioms weight_data
#print axioms shift_gradient
#print axioms shift_flow

end DefinableGradient.OpenTime

