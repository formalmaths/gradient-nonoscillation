module

public import DefinableGradient.Reference
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Calculus.Deriv.AffineMap

/-!
# Open domains, escape, and global incidence

Lemma 7.1 (lem:open-limit), Incidence at a finite limit on an open domain.
Lemma 7.2 (lem:open-cluster), Convergence from a finite cluster point.
Proposition 7.3 (nri:annular), Incidence under the annular bound.
Lemma 7.4 (lem:exterior-decay), Metric extension after inversion. Its proof
uses the segment estimate below and finishes in ExteriorDifferential.
-/

@[expose] public section

noncomputable section

open Set
open scoped Matrix.Norms.L2Operator

namespace DefinableGradient

/-- Lemmas 7.1 (lem:open-limit) and 7.2 (lem:open-cluster). At the right end, the limsup of the
given nonnegative function is zero. -/
def RightLimitZero (J : Set ℝ) (r : ℝ → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ s ∈ J, ∀ t ∈ J, s < t → r t < δ

/-- Lemmas 7.1 (lem:open-limit) and 7.2 (lem:open-cluster), positive clock and flow. -/
def OpenClockFlow {n : ℕ} (J : Set ℝ) (U : Set (Point n)) (F : Point n → ℝ)
    (M : Point n → Mat n) (ρ : ℝ → ℝ) (θ : ℝ → Point n) : Prop :=
  J.Nonempty ∧ IsOpen J ∧ J.OrdConnected ∧ ContinuousOn ρ J ∧ (∀ t ∈ J, 0 < ρ t) ∧
    ContDiffOn ℝ 1 θ J ∧ MapsTo θ J U ∧
    ∀ t ∈ J, HasDerivAt θ ((-ρ t) • metricGradient M F (θ t)) t

/-- Lemma 7.1 (lem:open-limit), proved as `open_limit_original`. -/
def OpenLimitStatement : Prop :=
  ∀ (S : OMinimal) (n : ℕ+) (p : Point n) (L ε α : ℝ),
    0 < L → 0 < ε → α ∈ Ioc (0 : ℝ) 1 →
  ∀ U : Set (Point n), IsOpen U → S.DefSet U →
  ∀ F : Point n → ℝ, ContDiffOn ℝ 1 F U → S.DefScalar U F →
  ∀ A : Set (Point n), A ⊆ U → S.DefSet A →
  let V := Metric.ball p ε
  ∀ M N : Point n → Mat n, ContinuousOn N V → S.DefMatrix V N →
  MetricValues U M → MetricValues V N → EqOn M N (U ∩ V) →
  AnnularBound (d := n) (U := V) (fun z ↦ N z.val) p L ε α →
  ∀ J ρ θ, OpenClockFlow J U F M ρ θ → RightLimitZero J (fun t ↦ ‖θ t - p‖) →
    ∃ s ∈ J, ∃ e ∈ ({0, 1} : Set ℕ), ∀ t ∈ J ∩ Ici s, Blocks.hit θ A t = e

/-- Lemma 7.2 (lem:open-cluster), proved in OpenCluster. No definability is
required of the metric or of the clock. -/
def OpenClusterStatement : Prop :=
  ∀ (S : OMinimal) (n : ℕ+) (p : Point n) (R K : ℝ), 0 < R → 0 < K →
  ∀ U : Set (Point n), IsOpen U →
  let D := U ∩ Metric.ball p R
  ∀ F : Point n → ℝ, ContDiffOn ℝ 1 F U → S.DefSet D → S.DefScalar D F →
  ∀ M : Point n → Mat n, MetricValues U M →
  (∀ z ∈ D, ‖M z‖ + ‖(M z)⁻¹‖ ≤ K) →
  ∀ J ρ θ, OpenClockFlow J U F M ρ θ → LowerLimitZero J 1 (fun t ↦ ‖θ t - p‖) →
    RightLimitZero J (fun t ↦ ‖θ t - p‖)

/-- The oriented open interval in Proposition 7.3 (nri:annular). -/
def OrientedTail (J : Set ℝ) (z T : ℝ) : Set ℝ :=
  ((fun t ↦ z * t) '' J) ∩ Ioi (z * T)

/-- Proposition 7.3 (nri:annular). The data and hypotheses for one end. -/
structure AnnularEnd (S : OMinimal) {n : ℕ+} (U : Set (Point n))
    (M : Point n → Mat n) (J : Set ℝ) (θ : ℝ → Point n) (z : ℝ) where
  p : Point n
  v : ℝ
  hv : IsSign v
  T : ℝ
  hT : T ∈ J
  L : ℝ
  ε : ℝ
  β : ℝ
  hL : 0 < L
  hε : 0 < ε
  hβ : β ∈ Ioc (0 : ℝ) 1
  φ : Point n → Point n
  Q : Point n → Mat n
  chartRange : MapsTo φ {y | v = 1 ∨ y ≠ 0} {y | v = 1 ∨ y ≠ 0}
  chart : ∀ y, v = 1 ∨ y ≠ 0 →
    φ y = ‖y‖ ^ (v - 1) • y ∧
    Q y = 1 + ((v - 1) * ‖y‖ ^ (v - 1)) • Matrix.vecMulVec y.ofLp y.ofLp
  N : Point n → Mat n
  cont : ContinuousOn N (Metric.ball 0 ε)
  defN : S.DefMatrix (Metric.ball 0 ε) N
  metric : MetricValues (Metric.ball 0 ε) N
  annular : AnnularBound (d := n) (U := Metric.ball 0 ε) (fun y ↦ N y.val) 0 L ε β
  conformal : ∀ y ∈ Metric.ball (0 : Point n) ε, y ≠ 0 → p + φ y ∈ U →
    (Matrix.trace (N y))⁻¹ • N y =
      Q y * ((Matrix.trace (M (p + φ y)))⁻¹ • M (p + φ y)) * Q y
  inChart : ∀ r ∈ OrientedTail J z T, v = 1 ∨ θ (z * r) - p ≠ 0
  cluster : LowerLimitZero (OrientedTail J z T) 1 (fun r ↦ ‖θ (z * r) - p‖ ^ v)

/-- Proposition 7.3 (nri:annular). All three conclusions of `annular_original`. -/
def AnnularIncidenceStatement : Prop :=
  ∀ (S : OMinimal) (n : ℕ+) (U : Set (Point n)), IsOpen U → S.DefSet U →
  ∀ F : Point n → ℝ, ContDiffOn ℝ 1 F U → S.DefScalar U F →
  ∀ A : Set (Point n), A ⊆ U → S.DefSet A →
  ∀ M : Point n → Mat n, ContinuousOn M U → MetricValues U M →
  ∀ I : Set ℝ, Convex ℝ I →
  let J := interior I
  ∀ θ : ℝ → Point n, ContDiffOn ℝ 1 θ I → MapsTo θ I U →
  (∀ t ∈ J, HasDerivAt θ (-metricGradient M F (θ t)) t) →
  ∀ Z : Set ℝ, Z.Nonempty → (∀ z ∈ Z, IsSign z) →
  ∀ D : ∀ z : Z, AnnularEnd S (n := n) U M J θ z.val,
    (∀ z : Z, RightLimitZero (OrientedTail J z.val (D z).T)
      (fun r ↦ ‖θ (z.val * r) - (D z).p‖ ^ (D z).v)) ∧
    (∀ z : Z, ∃ d ∈ OrientedTail J z.val (D z).T, ∃ e ∈ ({0, 1} : Set ℕ),
      ∀ r ∈ OrientedTail J z.val (D z).T ∩ Ici d, Blocks.hit θ A (z.val * r) = e) ∧
    (∀ s ∈ J, S.DefMatrix U M → LocallyLipschitzOn U M →
      ∃ H : Set (Set ℝ), (∀ C ∈ H, C ⊆ I ∧ Convex ℝ C) ∧ H.Finite ∧
        (I ∩ θ ⁻¹' A) ∩ (⋃ z ∈ Z, {t ∈ I | 0 ≤ z * (t - s)}) = ⋃₀ H)

/-- Lemma 7.4 (lem:exterior-decay), proved as exterior_decay. -/
def ExteriorDecayStatement : Prop :=
  ∀ (S : OMinimal) (n : ℕ+) (R L β : ℝ), 0 < R → 0 < L → β ∈ Ioc (0 : ℝ) 1 →
  let E := {x : Point n | R < ‖x‖}
  ∀ M : Point n → Mat n, ContDiffOn ℝ 1 M E → S.DefMatrix E M → MetricValues E M →
  (∀ x ∈ E, ‖M x - 1‖ ≤ L * ‖x‖ ^ (-β) ∧ ‖fderiv ℝ M x‖ ≤ L * ‖x‖ ^ (-1 - β)) →
  let B := Metric.ball (0 : Point n) R⁻¹
  let V := B \ {0}
  ∀ (j : Point n → Point n) (Q : Point n → Mat n), MapsTo j V E →
  (∀ y ∈ V, j y = ‖y‖ ^ (-2 : ℝ) • y ∧
    Q y = 1 - (2 * ‖y‖ ^ (-2 : ℝ)) • Matrix.vecMulVec y.ofLp y.ofLp) →
  ∀ N : Point n → Mat n, N 0 = 1 → (∀ y ∈ V, N y = Q y * M (j y) * Q y) →
    (ContinuousOn N B ∧ S.DefMatrix B N) ∧ MetricValues B N ∧
    AnnularBound (d := n) (U := B) (fun y ↦ N y.val) 0 (18 * L) R⁻¹ β

#print axioms RightLimitZero
#print axioms OpenClockFlow
#print axioms OpenLimitStatement
#print axioms OpenClusterStatement
#print axioms OrientedTail
#print axioms AnnularIncidenceStatement
#print axioms ExteriorDecayStatement


#print axioms AnnularEnd

/-- Lemma 7.4 (lem:exterior-decay), from eq:decay-derivative to eq:decay-segment.
The bound on the derivative is an explicit hypothesis in this subproof. -/
theorem exterior_decay_segment {n : ℕ+} {R L β : ℝ}
    (hL : 0 < L) (hβ : β ∈ Ioc (0 : ℝ) 1) (N : Point n → Mat n)
    (hN : ContDiffOn ℝ 1 N (Metric.ball 0 R⁻¹ \ {0}))
    (hder : ∀ y ∈ Metric.ball (0 : Point n) R⁻¹ \ {0},
      ‖fderiv ℝ N y‖ ≤ 9 * L * ‖y‖ ^ (β - 1)) :
    AnnularBound (d := n) (U := Metric.ball 0 R⁻¹) (fun y ↦ N y.val) 0 (18 * L) R⁻¹ β := by
  intro y w hy _ hw
  rw [sub_zero] at hy hw ⊢
  let γ : ℝ → Point n := AffineMap.lineMap y.val w.val
  have hhalf (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ‖y.val‖ / 2 ≤ ‖γ t‖ := by
    have heq : ‖γ t - y.val‖ = t * ‖y.val - w.val‖ := by
      simp only [γ, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_sub_cancel_right,
        norm_smul, Real.norm_of_nonneg ht.1, norm_sub_rev w.val y.val]
    have hdist := mul_le_of_le_one_left (norm_nonneg (y.val - w.val)) ht.2
    have hd := norm_sub_norm_le y.val (γ t)
    rw [norm_sub_rev, heq] at hd
    linarith
  let V := Metric.ball (0 : Point n) R⁻¹ \ {0}
  have hV : IsOpen V := Metric.isOpen_ball.sdiff isClosed_singleton
  have hin : MapsTo γ (Icc 0 1) V := by
    intro t ht
    exact ⟨(convex_ball 0 R⁻¹).lineMap_mem y.property w.property ht,
      norm_pos_iff.mp (lt_of_lt_of_le (half_pos hy) (hhalf t ht))⟩
  have hg (t : ℝ) : HasDerivAt γ (w.val - y.val) t := AffineMap.hasDerivAt_lineMap
  have hgc : ContinuousOn γ (Icc 0 1) := fun t _ ↦ (hg t).continuousAt.continuousWithinAt
  let g := fun t ↦ fderiv ℝ N (γ t) (w.val - y.val)
  have hc : ContinuousOn g (Icc 0 1) :=
    ((hN.continuousOn_fderiv_of_isOpen hV le_rfl).comp hgc hin).clm_apply continuousOn_const
  have ht (t : ℝ) (ht' : t ∈ Ioo (0 : ℝ) 1) : HasDerivAt (N ∘ γ) (g t) t := by
    have hmem := hV.mem_nhds (hin (Ioo_subset_Icc_self ht'))
    exact ((hN.differentiableOn one_ne_zero).differentiableAt hmem).hasFDerivAt.comp_hasDerivAt
      t (hg t)
  have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    (hN.continuousOn.comp hgc hin) ht (hc.intervalIntegrable_of_Icc zero_le_one)
  have hint : (∫ t in (0 : ℝ)..1, g t) = N w.val - N y.val := by
    simpa only [Function.comp_apply, γ, AffineMap.lineMap_apply_one,
      AffineMap.lineMap_apply_zero] using heq
  have hb : ‖∫ t in (0 : ℝ)..1, g t‖ ≤
      9 * L * (‖y.val‖ / 2) ^ (β - 1) * ‖y.val - w.val‖ := by
    have hbound (t : ℝ) (ht : t ∈ uIoc (0 : ℝ) 1) : ‖g t‖ ≤
        9 * L * (‖y.val‖ / 2) ^ (β - 1) * ‖y.val - w.val‖ := by
      rw [uIoc_of_le zero_le_one] at ht
      have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
      refine ((fderiv ℝ N (γ t)).le_opNorm (w.val - y.val)).trans ?_
      rw [norm_sub_rev w.val y.val]
      exact mul_le_mul_of_nonneg_right ((hder _ (hin ht')).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos
          (half_pos hy) (hhalf t ht') (sub_nonpos.mpr hβ.2)) (by positivity))) (norm_nonneg _)
    simpa using intervalIntegral.norm_integral_le_of_norm_le_const hbound
  rw [hint, norm_sub_rev] at hb
  refine hb.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  have hpow : (2 : ℝ) ^ (1 - β) ≤ 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (show 1 - β ≤ 1 by linarith [hβ.1])
  rw [Real.div_rpow (norm_nonneg _) (by norm_num), div_eq_mul_inv,
    ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), neg_sub]
  calc
    _ ≤ 9 * L * (‖y.val‖ ^ (β - 1) * 2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow (by positivity)) (by positivity)
    _ = _ := by ring

#print axioms exterior_decay_segment

/-- Lemma 7.4 (lem:exterior-decay), eq:decay-reflection and eq:decay-differentials. -/
theorem reflection_identities {n : ℕ+} {y : Point n} (hy : y ≠ 0)
    (Q : Mat n) (hQ : Q = 1 - (2 * ‖y‖ ^ (-2 : ℝ)) • Matrix.vecMulVec y.ofLp y.ofLp) :
    Q.transpose = Q ∧ Q * Q = 1 ∧ Q ∈ unitary (Mat n) := by
  let V := Matrix.vecMulVec y.ofLp y.ofLp
  let r := 2 * ‖y‖ ^ (-2 : ℝ)
  have hT : Q.transpose = Q := by
    rw [hQ, Matrix.transpose_sub, Matrix.transpose_one,
      Matrix.transpose_smul, Matrix.transpose_vecMulVec]
  have hdot : dotProduct y.ofLp y.ofLp = ‖y‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [dotProduct, Real.norm_eq_abs, sq_abs]
    simp only [sq]
  have hV : V * V = (‖y‖ ^ 2) • V := by
    unfold V
    rw [Matrix.vecMulVec_mul_vecMulVec, hdot]
    ext i j
    simp [Matrix.vecMulVec, mul_left_comm]
  have hr : r * ‖y‖ ^ 2 = 2 := by
    unfold r
    rw [Real.rpow_neg (norm_nonneg _), Real.rpow_two, mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hy)), mul_one]
  have hsq : Q * Q = 1 := by
    change Q = 1 - r • V at hQ
    rw [hQ, sub_mul, one_mul, mul_sub, mul_one, smul_mul_assoc, mul_smul_comm,
      hV, smul_smul, smul_smul, mul_assoc, hr, show r * 2 = r + r by ring, add_smul]
    abel
  have hstar : star Q = Q := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial, hT]
  exact ⟨hT, hsq, by rw [Unitary.mem_iff]; simp [hstar, hsq]⟩

/-- Lemma 7.4(ii) (lem:exterior-decay). Reflection preserves positive definiteness. -/
theorem exterior_decay_positive {n : ℕ+} {R : ℝ}
    {M : Point n → Mat n} (hm : MetricValues {x | R < ‖x‖} M)
    (j : Point n → Point n) (Q N : Point n → Mat n)
    (hj : MapsTo j (Metric.ball 0 R⁻¹ \ {0}) {x | R < ‖x‖})
    (hq : ∀ y ∈ Metric.ball (0 : Point n) R⁻¹ \ {0},
      Q y = 1 - (2 * ‖y‖ ^ (-2 : ℝ)) • Matrix.vecMulVec y.ofLp y.ofLp)
    (hn : N 0 = 1) (he : ∀ y ∈ Metric.ball (0 : Point n) R⁻¹ \ {0},
      N y = Q y * M (j y) * Q y) : MetricValues (Metric.ball 0 R⁻¹) N := by
  intro y hy
  by_cases hy0 : y = 0
  · rw [hy0, hn]
    exact ⟨Matrix.transpose_one.symm, Matrix.PosDef.one⟩
  have hv : y ∈ Metric.ball (0 : Point n) R⁻¹ \ {0} := ⟨hy, hy0⟩
  obtain ⟨ht, hsq, _⟩ := reflection_identities hy0 (Q y) (hq y hv)
  obtain ⟨hs, hp⟩ := hm _ (hj hv)
  have hi : Function.Injective (Q y).mulVec := by
    intro a b hab
    have hab' := congrArg (Q y).mulVec hab
    simpa only [Matrix.mulVec_mulVec, hsq, Matrix.one_mulVec] using hab'
  rw [he y hv]
  constructor
  · rw [Matrix.transpose_mul, Matrix.transpose_mul, ht, ← hs, mul_assoc]
  · have h := hp.conjTranspose_mul_mul_same hi
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial, ht] at h

#print axioms reflection_identities
#print axioms exterior_decay_positive

end DefinableGradient
