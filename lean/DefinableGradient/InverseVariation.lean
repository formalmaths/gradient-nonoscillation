module

public import DefinableGradient.InverseBlock
public import DefinableGradient.InverseCoordinates
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Linarith

/-! # Variation of the derivative on the chart ball in Lemma 2.45 -/

@[expose] public section
noncomputable section
open Set Filter Topology WithLp Matrix
open scoped Matrix.Norms.L2Operator
namespace DefinableGradient.NormalChart
open Formula Minimum OMinimal

variable {𝓢 : OMinimal} {m : ℕ} {p k : ℕ+} {H : ℝ}
  {δ : Point m → ℝ} {U : Set (Point m)} {h : Point m → Point k}
  {N : Point m → Matrix (Fin (m + k.val)) (Fin k) ℝ}
  {P : Point m → Point (m + k.val)} {S : Point m → Mat (m + k.val)}
  {Φ : Point m × Point k → Point (m + k.val)}

/-- Lemma 2.45 (eq:chart:variation), differentiate the sum of the
position and the moving normal frame on the open base. -/
theorem ChartBounds.chart_deriv (hb : ChartBounds 𝓢 m p k H δ U h N P S Φ)
    (ho : IsOpen U) {b : Point m} (hx : b ∈ U) (v : Point k) (s : Point m) (t : Point k) :
    fderiv ℝ (Φ ∘ unpack m k.val) (concatenate b v) (concatenate s t) =
      chartAction (S b) (concatenate s t) + chartAction (fderiv ℝ N b s) v := by
  let q := concatenate b v
  let J := unpack m k.val
  have he : (J q).1 = b := congrArg Prod.fst (unpack_cat b v)
  have hq : (J q).1 ∈ U := he.symm ▸ hx
  have hne : (p.val : WithTop ℕ∞) ≠ 0 := by exact_mod_cast p.pos.ne'
  have hp : ContDiffOn ℝ p.val P U :=
    hb.regularP.of_le (by exact_mod_cast Nat.le_succ p.val)
  have hf := ((hp.differentiableOn hne).differentiableAt (ho.mem_nhds hq)).hasFDerivAt
  have hn := ((hb.regularN.differentiableOn hne).differentiableAt (ho.mem_nhds hq)).hasFDerivAt
  have hd := J.hasFDerivAt (x := q)
  have h₁ := hf.comp (f := fun y ↦ (J y).1) q hd.fst
  have h₂ := (chartAction.hasFDerivAt.comp q
    (hn.comp (f := fun y ↦ (J y).1) q hd.fst)).clm_apply hd.snd
  have hΦ : Φ ∘ J =ᶠ[𝓝 q] fun y ↦ P (J y).1 + chartAction (N (J y).1) (J y).2 := by
    filter_upwards [hd.fst.continuousAt (ho.mem_nhds hq)] with y hy
    exact hb.chart _ hy _
  have hd' := (h₁.add h₂).congr_of_eventuallyEq (f₁ := Φ ∘ J) hΦ
  rw [hd'.fderiv, hb.block_apply b hx]
  simp [q, J, add_assoc]

/-- Lemma 2.45 (eq:chart:variation), the first inequality. The block
difference and the frame term are both measured against a single bound K. -/
theorem ChartBounds.variation_pair (hb : ChartBounds 𝓢 m p k H δ U h N P S Φ)
    (ho : IsOpen U) {D : Set (Point m)} (hD : Convex ℝ D) (hsub : D ⊆ U)
    {K : ℝ} (hK : 0 ≤ K) (hbd : ∀ y ∈ D, ‖fderiv ℝ (fderiv ℝ P) y‖ + ‖fderiv ℝ N y‖ ≤ K)
    {u b : Point m} (hu : u ∈ D) (hx : b ∈ D) (v : Point k) :
    ‖fderiv ℝ (Φ ∘ unpack m k.val) (concatenate b v) - chartAction (S u)‖ ≤
      K * (‖b - u‖ + ‖v‖) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro w
  obtain ⟨⟨s,t⟩, rfl⟩ := (unpack m k.val).symm.surjective w
  change ‖fderiv ℝ (Φ ∘ unpack m k.val) (concatenate b v) (concatenate s t) -
    chartAction (S u) (concatenate s t)‖ ≤ K * (‖b - u‖ + ‖v‖) * ‖concatenate s t‖
  rw [hb.chart_deriv ho (hsub hx), add_sub_right_comm]
  have hn : ‖fderiv ℝ N b‖ ≤ K := (le_add_of_nonneg_left (norm_nonneg _)).trans (hbd b hx)
  refine (norm_add_le _ _).trans ?_
  have hdn := ((fderiv ℝ N b).le_opNorm s).trans
    (mul_le_mul hn (Fourth.norm_first s t) (norm_nonneg _) hK)
  have hp := (chart_action_bound (fderiv ℝ N b s) v).trans
    (mul_le_mul_of_nonneg_right hdn (norm_nonneg _))
  refine (add_le_add (hb.block_lipschitz ho hD hsub hK hbd hu hx s t) hp).trans ?_
  exact le_of_eq (by ring)

#print axioms ChartBounds.chart_deriv
#print axioms ChartBounds.variation_pair

/-- Lemma 2.45 (eq:chart:variation), the derivative bound on the
projection of the chart ball using the distance lower bound δ(u)/2. -/
theorem ChartBounds.variation_base (hb : ChartBounds 𝓢 m p k H δ U h N P S Φ)
    (hδ : ∀ u v, |δ u - δ v| ≤ ‖u - v‖) (hU : U = {u | 0 < δ u})
    (u : Point m) (hu : u ∈ U) (y : Point m)
    (hy : y ∈ Metric.closedBall u ((8 * H ^ 2)⁻¹ * δ u)) :
    y ∈ U ∧ ‖fderiv ℝ (fderiv ℝ P) y‖ + ‖fderiv ℝ N y‖ ≤ 2 * H * (δ u)⁻¹ := by
  have hdu : 0 < δ u := hU.subset hu
  have ha : (8 * H ^ 2)⁻¹ ≤ (1 : ℝ) / 2 := by
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by nlinarith [hb.bound])
  have hq : ‖concatenate y (0 : Point k) - concatenate u (0 : Point k)‖ ≤
      (8 * H ^ 2)⁻¹ * δ u := by
    rw [Fourth.cat_sub, sub_self]
    have he : ‖concatenate (y - u) (0 : Point k)‖ = ‖y - u‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), Fourth.norm_cat,
        norm_zero, zero_pow (by decide : 2 ≠ 0), add_zero]
    rw [he, ← dist_eq_norm]
    exact Metric.mem_closedBall.mp hy
  obtain ⟨hy', hle, hle', _⟩ := ball_subset δ hδ _ ha u y hdu (0 : Point k) hq
  have hyU : y ∈ U := by rw [hU]; exact hy'
  refine ⟨hyU, ?_⟩
  have hb' := hb.estimate y hyU
  have hdelay := mul_le_mul_of_nonneg_right (hle'.trans hle)
    (add_nonneg (norm_nonneg (fderiv ℝ (fderiv ℝ P) y)) (norm_nonneg (fderiv ℝ N y)))
  rw [← div_eq_mul_inv, le_div_iff₀ hdu]
  nlinarith only [hdelay, hb', norm_nonneg (S y), norm_nonneg ((S y)⁻¹)]

/-- Lemma 2.45 (nri:s2:inverse), eq:chart:variation. Compare to the
central block in Euclidean operator norm, with both projections bounded
by the distance in the product. -/
theorem ChartBounds.variation (hb : ChartBounds 𝓢 m p k H δ U h N P S Φ)
    (hδ : ∀ u v, |δ u - δ v| ≤ ‖u - v‖) (hU : U = {u | 0 < δ u})
    (u : Point m) (hu : u ∈ U) (q : Point (m + k.val))
    (hq : ‖q - concatenate u (0 : Point k)‖ ≤ (8 * H ^ 2)⁻¹ * δ u) :
    ‖fderiv ℝ (Φ ∘ unpack m k.val) q - (Matrix.toEuclideanLin (S u)).toContinuousLinearMap‖ ≤
      4 * H * (δ u)⁻¹ * ‖q - concatenate u (0 : Point k)‖ := by
  obtain ⟨⟨b,v⟩, rfl⟩ := (unpack m k.val).symm.surjective q
  change ‖concatenate b v - concatenate u (0 : Point k)‖ ≤ _ at hq
  change ‖fderiv ℝ (Φ ∘ unpack m k.val) (concatenate b v) - chartAction (S u)‖ ≤
    4 * H * (δ u)⁻¹ * ‖concatenate b v - concatenate u (0 : Point k)‖
  rw [Fourth.cat_sub, sub_zero] at hq ⊢
  have hdu : 0 < δ u := hU.subset hu
  have hH : 0 < H := zero_lt_one.trans_le hb.bound
  let D := Metric.closedBall u ((8 * H ^ 2)⁻¹ * δ u)
  have huD : u ∈ D := Metric.mem_closedBall_self (by positivity)
  have hbD : b ∈ D := Metric.mem_closedBall.mpr (by
    rw [dist_eq_norm]
    exact (Fourth.norm_first _ _).trans hq)
  have hK : 0 ≤ 2 * H * (δ u)⁻¹ := by positivity
  have hbase := hb.variation_base hδ hU u hu
  have hsub : D ⊆ U := fun y hy ↦ (hbase y hy).1
  refine (hb.variation_pair (open_U hδ hU) (convex_closedBall u _) hsub hK
    (fun y hy ↦ (hbase y hy).2) huD hbD v).trans ?_
  refine (mul_le_mul_of_nonneg_left
    (add_le_add (Fourth.norm_first (b - u) v) (chart_second_bound (b - u) v)) hK).trans ?_
  exact le_of_eq (by ring)

#print axioms ChartBounds.variation_base
#print axioms ChartBounds.variation

end DefinableGradient.NormalChart
