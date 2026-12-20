module

public import DefinableGradient.ClusterUnary
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# A primitive for the signed coordinate sum in Lemma 7.2

With a fixed sign for each coordinate derivative the sum of their absolute
values has an explicit primitive. Its derivative dominates the speed, so it
can replace the integral of the speed in the distance estimate.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace DefinableGradient.Cluster

/-- Lemma 7.2 (lem:open-cluster), the pointwise inequality underlying
eq:cluster-length follows by expanding in the canonical orthonormal basis. -/
theorem norm_le_abs_sum {n : ℕ} (x : Point n) : ‖x‖ ≤ ∑ i, |x i| := by
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  have h := norm_sum_le Finset.univ (fun i ↦ e.repr x i • e i)
  rw [e.sum_repr] at h
  simpa only [norm_smul, e.norm_eq_one, mul_one, Real.norm_eq_abs,
    e, EuclideanSpace.basisFun_repr] using h

/-- Lemma 7.2 (lem:open-cluster), the coordinate derivative of a curve
at a differentiability point. -/
theorem coord_derivative {n : ℕ} {σ : ℝ → Point n} {u : ℝ}
    (hd : DifferentiableAt ℝ σ u) (i : Fin n) :
    HasDerivAt (fun t ↦ σ t i) (deriv σ u i) u :=
  (PiLp.proj 2 (fun _ : Fin n ↦ ℝ) i : Point n →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt u
    hd.hasDerivAt

/-- Lemma 7.2 (lem:open-cluster), alternative to the integration and
substitution steps in eq:cluster-length and eq:cluster-distance. Multiply
the signed coordinate increments by the angle factor $2K^2$. -/
theorem primitive {n : ℕ+} (K : ℝ) {b : ℝ} (hb : 0 < b)
    {σ : ℝ → Point n} {l : Point n} {c : Fin n → ℝ}
    (hl : Tendsto σ (𝓝[>] 0) (𝓝 l)) (hc : ContDiffOn ℝ 1 σ (Ioo 0 b))
    (hs : ∀ i, ∀ u ∈ Ioo 0 b, c i * deriv σ u i = |deriv σ u i|) :
    ∃ B : ℝ → ℝ, ContinuousOn B (Ico 0 b) ∧ B 0 = 0 ∧ (∀ u ∈ Ico 0 b, 0 ≤ B u) ∧
      ∀ u ∈ Ioo 0 b, DifferentiableAt ℝ B u ∧ 2 * K^2 * ‖deriv σ u‖ ≤ deriv B u := by
  let v := fun u : ℝ ↦ if u = 0 then l else σ u
  have he : EqOn v σ (Ioo 0 b) := fun _ hu ↦ ite_eq_right hu.1.ne'
  have hvc : ContinuousOn v (Ico 0 b) := by
    intro u hu
    rcases hu.1.eq_or_lt with h | h
    · subst u
      have hv : ContinuousWithinAt v (Ioi 0) 0 := by
        change Tendsto v (𝓝[>] 0) (𝓝 (v 0))
        rw [show v 0 = l from ite_eq_left rfl]
        apply hl.congr'
        filter_upwards [self_mem_nhdsWithin] with t ht
        exact (ite_eq_right (show 0 < t from ht).ne').symm
      apply (continuousWithinAt_insert_self.mpr hv).mono
      intro t ht
      exact ht.1.eq_or_lt.imp Eq.symm id
    · have hi : u ∈ Ioo 0 b := ⟨h, hu.2⟩
      exact ((hc.continuousOn.congr he).continuousAt (isOpen_Ioo.mem_nhds hi)).continuousWithinAt
  let B : ℝ → ℝ := fun t ↦ 2 * K ^ 2 * ∑ i, c i * (v t i - l i)
  have hzero : B 0 = 0 := by simp [B, v]
  have hcont : ContinuousOn B (Ico 0 b) := by
    apply continuousOn_const.mul
    apply continuousOn_finsetSum
    intro i _
    exact continuousOn_const.mul
      (((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).comp_continuousOn hvc).sub
        continuousOn_const)
  have hder (u : ℝ) (hu : u ∈ Ioo 0 b) :
      DifferentiableAt ℝ B u ∧ 2 * K^2 * ‖deriv σ u‖ ≤ deriv B u := by
    have hd := (hc.differentiableOn one_ne_zero u hu).differentiableAt (isOpen_Ioo.mem_nhds hu)
    have hi (i : Fin n) : HasDerivAt (fun t ↦ c i * (v t i - l i)) |deriv σ u i| u := by
      rw [← hs i u hu]
      apply (((coord_derivative hd i).sub_const (l i)).const_mul (c i)).congr_of_eventuallyEq
      filter_upwards [isOpen_Ioo.mem_nhds hu] with t ht
      rw [he ht]
    have hB : HasDerivAt B (2 * K^2 * ∑ i, |deriv σ u i|) u :=
      (HasDerivAt.fun_sum (u := Finset.univ) (fun i _ ↦ hi i)).const_mul _
    exact ⟨hB.differentiableAt, hB.deriv.symm ▸
      mul_le_mul_of_nonneg_left (norm_le_abs_sum (deriv σ u)) (by positivity)⟩
  have hm : MonotoneOn B (Ico 0 b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ico _ _) hcont
    · rw [interior_Ico]
      exact fun u hu ↦ (hder u hu).1.differentiableWithinAt
    · rw [interior_Ico]
      exact fun u hu ↦ le_trans (by positivity) (hder u hu).2
  refine ⟨B, hcont, hzero, ?_, hder⟩
  intro u hu
  exact hzero ▸ hm (left_mem_Ico.mpr hb) hu hu.1

#print axioms norm_le_abs_sum
#print axioms coord_derivative
#print axioms primitive

end DefinableGradient.Cluster
