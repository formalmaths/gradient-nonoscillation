module

public import DefinableGradient.WorkOrderLeibniz

/-! # Lipschitz continuity and derivative of the clipped work -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Levels.WorkOrder
open Matrix OMinimal Formula Minimum NormalChart

variable {m r : ℕ} {V : Set (Point m)} {f : Fin r → Point m × ℝ → ℝ}
    {s t δ M : ℝ} {z : ℝ → Point m} {ξ : Fin r → ℝ → ℝ}

/-- Theorem 3.32 (nri:tilted:order, eq:work-clipped).
Clipped work wδ, with base z and moving labels ξ. -/
def clipped (f : Fin r → Point m × ℝ → ℝ) (z : ℝ → Point m)
    (ξ : Fin r → ℝ → ℝ) (δ x : ℝ) :=
  ∑ i, integral (f i) δ (z x,clip δ (ξ i x))

/-- Theorem 3.32 (nri:tilted:order, eq:work-derivative).
Sum the Lipschitz bounds on the same closed interval. -/
theorem sum_lipschitz {g : Fin r → ℝ → ℝ} (h : ∀ i, ∃ K, LipschitzOnWith K (g i) (Icc s t)) :
    ∃ K, LipschitzOnWith K (fun x ↦ ∑ i, g i x) (Icc s t) := by
  choose K hK using h
  refine ⟨∑ i, K i,LipschitzOnWith.of_dist_le_mul ?_⟩
  intro a ha b hb
  rw [Real.dist_eq,← Finset.sum_sub_distrib,NNReal.coe_sum,Finset.sum_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦
    (Real.dist_eq _ _).ge.trans ((hK i).dist_le_mul a ha b hb))

/-- Theorem 3.32 (nri:tilted:order, eq:work-derivative).
The sum has a common exceptional null set. Retain the exact
horizontal and moving-boundary contributions. -/
theorem clipped_derivative (ho : IsOpen V) (hd : δ ∈ Ioo (0 : ℝ) (1 / 2))
    (hf : ∀ i, ContDiffOn ℝ 1 (f i) (V ×ˢ Ioo 0 1)) (hz : ContDiffOn ℝ 1 z (Icc s t))
    (hy : MapsTo z (Icc s t) V)
    (hξ : ∀ i, ContinuousOn (ξ i) (Icc s t) ∧
      ∀ x ∈ Icc s t, ξ i x ∈ Ioo 0 1 → ContDiffWithinAt ℝ 1 (ξ i) (Icc s t) x) :
    (∃ L, LipschitzOnWith L (clipped f z ξ δ) (Icc s t)) ∧
    ∀ᵐ x : ℝ, x ∈ Ioo s t → deriv (clipped f z ξ δ) x =
      (∑ i, ∫ v in δ..clip δ (ξ i x), fderiv ℝ (fun a ↦ f i (a,v)) (z x) (deriv z x)) +
      ∑ i, if δ < ξ i x ∧ ξ i x < 1 - δ then f i (z x,ξ i x) * deriv (ξ i) x else 0 := by
  have h (i : Fin r) := clipped_band ho hd (hf i) hz hy (hξ i).1 (hξ i).2
  refine ⟨sum_lipschitz (fun i ↦ (h i).1),?_⟩
  filter_upwards [ae_all_iff.mpr (fun i ↦ (h i).2)] with x hx hxt
  rw [← Finset.sum_add_distrib]
  exact (HasDerivAt.fun_sum (u := Finset.univ) (fun i _ ↦ hx i hxt)).deriv

/-- Theorem 3.32 (nri:tilted:order, eq:work-integrand).
The full integral rows of ℓ pay for every clipped horizontal integral. -/
theorem horizontal_sum (hd : δ ∈ Ioo (0 : ℝ) (1 / 2)) {y c : Point m}
    (hi : ∀ i, IntervalIntegrable (fun v ↦ |fderiv ℝ (fun a ↦ f i (a, v)) y c|) volume 0 1)
    (b : Fin r → ℝ) :
    (∑ i, ∫ v in δ..clip δ (b i), fderiv ℝ (fun a ↦ f i (a,v)) y c) ≤
      ∑ i, ∫ v in (0 : ℝ)..1, |fderiv ℝ (fun a ↦ f i (a,v)) y c| := by
  apply Finset.sum_le_sum
  intro i _
  have hb := ((clip_data hd).2 (b i)).1
  exact (le_abs_self _).trans ((intervalIntegral.abs_integral_le_integral_abs hb.1).trans
    (intervalIntegral.integral_mono_interval hd.1.le hb.1
      (hb.2.trans (sub_le_self _ hd.1.le)) (Eventually.of_forall fun _ ↦ abs_nonneg _) (hi i)))

#print axioms clipped
#print axioms sum_lipschitz
#print axioms clipped_derivative
#print axioms horizontal_sum

end DefinableGradient.Levels.WorkOrder
