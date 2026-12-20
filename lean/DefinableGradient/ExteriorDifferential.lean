module

public import DefinableGradient.Exterior
public import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.Linarith

/-!
# Metric extension after inversion

Lemma 7.4 (lem:exterior-decay), equations eq:decay-differentials
through eq:decay-segment.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace

namespace DefinableGradient

namespace Exterior

variable {n : ℕ+} {R L β : ℝ} {M Q N : Point n → Mat n} {j : Point n → Point n}

/-- Lemma 7.4 (lem:exterior-decay). The Euclidean outer product has operator norm equal to the
product of norms. -/
theorem outer_norm (x y : Point n) :
    ‖Matrix.vecMulVec x.ofLp y.ofLp‖ = ‖x‖ * ‖y‖ := by
  have he : Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (Matrix.vecMulVec x.ofLp y.ofLp) =
      InnerProductSpace.rankOne ℝ x y := by
    apply ContinuousLinearMap.ext
    intro w
    have hd : dotProduct y.ofLp w.ofLp = ⟪y, w⟫ := by
      rw [PiLp.inner_apply]
      simp only [dotProduct, Real.inner_apply]
    apply PiLp.ext
    intro i
    rw [Matrix.ofLp_toEuclideanCLM, Matrix.vecMulVec_mulVec, hd,
      InnerProductSpace.rankOne_apply]
    exact mul_comm _ _
  rw [Matrix.cstar_norm_def, he, InnerProductSpace.norm_rankOne]

/-- Lemma 7.4 (lem:exterior-decay). Continuous bilinear form of the outer product for the product
rule. -/
def outer (n : ℕ+) : Point n →L[ℝ] Point n →L[ℝ] Mat n :=
  let b := LinearMap.mk₂ ℝ (fun x y : Point n ↦ Matrix.vecMulVec x.ofLp y.ofLp)
    (by intros; ext i k; simp [Matrix.vecMulVec, add_mul])
    (by intros; ext i k; simp [Matrix.vecMulVec, mul_assoc])
    (by intros; ext i k; simp [Matrix.vecMulVec, mul_add])
    (by intros; ext i k; simp [Matrix.vecMulVec, mul_left_comm])
  b.mkContinuous₂ 1 (fun x y ↦ by rw [one_mul]; exact (outer_norm x y).le)

/-- Lemma 7.4 (lem:exterior-decay), the normalized vector u. -/
def direction (y : Point n) : Point n := ‖y‖⁻¹ • y

/-- Lemma 7.4 (lem:exterior-decay). The inversion j away from the origin. -/
def inversion (y : Point n) : Point n := (‖y‖^2)⁻¹ • y

/-- Lemma 7.4 (lem:exterior-decay). The normalized vector has norm one. -/
theorem direction_norm {y : Point n} (hy : y ≠ 0) : ‖direction y‖ = 1 := by
  rw [direction, norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg _),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]

/-- Lemma 7.4 (lem:exterior-decay). Rank-one expansion in eq:decay-reflection. -/
theorem reflection_dir (y : Point n) :
    1 - (2 * ‖y‖ ^ (-2 : ℝ)) • Matrix.vecMulVec y.ofLp y.ofLp =
      1 - (2 : ℝ) • outer n (direction y) (direction y) := by
  change _ = 1 - (2 : ℝ) • Matrix.vecMulVec (direction y).ofLp (direction y).ofLp
  rw [Real.rpow_neg (norm_nonneg _), Real.rpow_two]
  ext i k
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, direction,
    PiLp.smul_apply, smul_eq_mul]
  ring

/-- Lemma 7.4 (lem:exterior-decay). Equation eq:decay-differentials. The tangent projection is
(Id+Q)/2. -/
theorem differentials {y : Point n} (hy : y ≠ 0) (q : Mat n)
    (hq : q = 1 - (2 * ‖y‖ ^ (-2 : ℝ)) • Matrix.vecMulVec y.ofLp y.ofLp) :
    HasFDerivAt inversion ((‖y‖ ^ 2)⁻¹ • Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) q) y ∧
    HasFDerivAt direction
      ((‖y‖⁻¹ / 2) • (1 + Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) q)) y := by
  have hnorm : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  have hsq : ‖y‖ ^ 2 ≠ 0 := pow_ne_zero _ hnorm
  have hact (w : Point n) : Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) q w =
      w + (-2 * (‖y‖ ^ 2)⁻¹ * ⟪y,w⟫) • y := by
    have he : q = euclideanQ (-1) y := by
      rw [hq, euclideanQ_off hy, show (-1 : ℝ) - 1 = -2 by norm_num, neg_mul,
        neg_smul, sub_eq_add_neg]
    rw [he]
    change Matrix.toEuclideanLin _ _ = _
    rw [euclideanQ_apply hy, show (-1 : ℝ) - 1 = -2 by norm_num,
      Real.rpow_neg (norm_nonneg _), Real.rpow_two]
  have hid := hasFDerivAt_id (𝕜 := ℝ) y
  have hn2 := hid.norm_sq
  have hn : HasFDerivAt norm ((1 / (2 * ‖y‖)) • (2 • (innerSL ℝ y))) y := by
    simpa only [id, Real.sqrt_sq (norm_nonneg _), ContinuousLinearMap.comp_id] using
      hn2.sqrt hsq
  constructor
  · have h := ((hasDerivAt_inv hsq).comp_hasFDerivAt y hn2).fun_smul hid
    apply h.congr_fderiv
    apply ContinuousLinearMap.ext
    intro w
    change (‖y‖ ^ 2)⁻¹ • w +
      (-((‖y‖ ^ 2) ^ 2)⁻¹ * (2 • ⟪y, w⟫)) • y =
      (‖y‖ ^ 2)⁻¹ • Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) q w
    rw [hact, smul_add, smul_smul]
    simp only [two_smul]
    congr 2
    ring
  · have h := ((hasDerivAt_inv hnorm).comp_hasFDerivAt y hn).fun_smul hid
    apply h.congr_fderiv
    apply ContinuousLinearMap.ext
    intro w
    change ‖y‖⁻¹ • w +
      (-(‖y‖ ^ 2)⁻¹ * ((1 / (2 * ‖y‖)) * (2 • ⟪y, w⟫))) • y =
      (‖y‖⁻¹ / 2) • (w + Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) q w)
    rw [hact, smul_add, smul_add, smul_smul, ← add_assoc, ← add_smul]
    simp only [two_smul]
    congr 2 <;> ring

#print axioms outer_norm
#print axioms outer
#print axioms direction
#print axioms inversion
#print axioms direction_norm
#print axioms reflection_dir
#print axioms differentials


/-- Lemma 7.4 (lem:exterior-decay). The operator norms in eq:decay-differentials, using
orthogonality of Q. -/
theorem radial_bounds {y : Point n} (hy : y ≠ 0) (q : Mat n)
    (hq : q = 1 - (2 * ‖y‖ ^ (-2 : ℝ)) • Matrix.vecMulVec y.ofLp y.ofLp) :
    ‖fderiv ℝ inversion y‖ = (‖y‖^2)⁻¹ ∧ ‖fderiv ℝ direction y‖ ≤ ‖y‖⁻¹ := by
  obtain ⟨hi, hu⟩ := differentials hy q hq
  have hq1 := CStarRing.norm_of_mem_unitary (reflection_identities hy _ hq).2.2
  constructor
  · rw [hi.fderiv, norm_smul, Matrix.l2_opNorm_toEuclideanCLM, hq1, mul_one,
      Real.norm_of_nonneg (by positivity)]
  · rw [hu.fderiv, norm_smul, Real.norm_of_nonneg (by positivity)]
    refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)).trans ?_
    rw [Matrix.l2_opNorm_toEuclideanCLM, hq1, norm_one]
    linarith

/-- Lemma 7.4 (lem:exterior-decay). Equation eq:decay-reflection-bound from the derivative of u ⊗
u. -/
theorem reflection_bound {y : Point n} (hy : y ≠ 0)
    (hq : ∀ᶠ v in 𝓝 y,
      Q v = 1 - (2 * ‖v‖ ^ (-2 : ℝ)) • Matrix.vecMulVec v.ofLp v.ofLp) :
    ‖fderiv ℝ Q y‖ ≤ 4 * ‖y‖⁻¹ := by
  have hu := (differentials hy _ hq.self_of_nhds).2.differentiableAt.hasFDerivAt
  have hv := (((outer n).hasFDerivAt.comp y hu).clm_apply hu).const_smul (2 : ℝ)
  have hq' := (hv.const_sub 1).congr_of_eventuallyEq (f₁ := Q) (by
    filter_upwards [hq] with v hv'
    exact hv'.trans (reflection_dir v))
  have hb (v w : Point n) : ‖outer n v w‖ = ‖v‖ * ‖w‖ := outer_norm v w
  have hu' := (radial_bounds hy _ hq.self_of_nhds).2
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro w
  have he : fderiv ℝ Q y w = -((2 : ℝ) •
      (outer n (direction y) (fderiv ℝ direction y w) +
        outer n (fderiv ℝ direction y w) (direction y))) := by
    rw [hq'.fderiv]
    rfl
  rw [he, norm_neg, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num : (0 : ℝ) ≤ 2)).trans ?_
  rw [hb, hb, direction_norm hy, one_mul, mul_one]
  have h := ((fderiv ℝ direction y).le_opNorm w).trans
    (mul_le_mul_of_nonneg_right hu' (norm_nonneg _))
  linarith

/-- Lemma 7.4 (lem:exterior-decay). Product rule for the operator norm, retaining multiplication
order. -/
theorem product_bound {A B : Point n → Mat n} {y : Point n}
    (ha : DifferentiableAt ℝ A y) (hb : DifferentiableAt ℝ B y) :
    ‖fderiv ℝ (A * B) y‖ ≤ ‖A y‖ * ‖fderiv ℝ B y‖ + ‖B y‖ * ‖fderiv ℝ A y‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro w
  have he : fderiv ℝ (A * B) y w =
      A y * fderiv ℝ B y w + fderiv ℝ A y w * B y := by
    rw [fderiv_mul' ha hb]
    rfl
  rw [he]
  refine (norm_add_le _ _).trans ((add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans ?_)
  refine (add_le_add
    (mul_le_mul_of_nonneg_left ((fderiv ℝ B y).le_opNorm w) (norm_nonneg _))
    (mul_le_mul_of_nonneg_right ((fderiv ℝ A y).le_opNorm w) (norm_nonneg _))).trans ?_
  exact le_of_eq (by ring)

/-- Lemma 7.4 (lem:exterior-decay). The product rule gives the first estimate in
eq:decay-derivative. -/
theorem conjugate_bound {H : Point n → Mat n} {y : Point n}
    (hq : DifferentiableAt ℝ Q y) (hh : DifferentiableAt ℝ H y)
    (hq' : Q y ∈ unitary (Mat n)) :
    ‖fderiv ℝ (Q * H * Q) y‖ ≤
      2 * ‖fderiv ℝ Q y‖ * ‖H y‖ + ‖fderiv ℝ H y‖ := by
  have h1 := CStarRing.norm_of_mem_unitary hq'
  refine (product_bound (hq.mul hh) hq).trans ?_
  rw [Pi.mul_apply, CStarRing.norm_mem_unitary_mul _ hq', h1, one_mul]
  have h := product_bound hq hh
  rw [h1, one_mul] at h
  linarith

#print axioms radial_bounds
#print axioms reflection_bound
#print axioms product_bound
#print axioms conjugate_bound


/-- Lemma 7.4 (lem:exterior-decay). Regularity on V, using the rational expression for j and the
outer product representation of Q. -/
theorem regularity {V : Set (Point n)} (hv : ∀ y ∈ V, y ≠ 0)
    (hq : ∀ y ∈ V, j y = ‖y‖ ^ (-2 : ℝ) • y ∧
      Q y = 1 - (2 * ‖y‖ ^ (-2 : ℝ)) • Matrix.vecMulVec y.ofLp y.ofLp) :
    ContDiffOn ℝ 1 j V ∧ ContDiffOn ℝ 1 Q V := by
  have hi : ContDiffOn ℝ 1 inversion (V : Set (Point n)) :=
    ((contDiff_norm_sq ℝ).contDiffOn.inv
      (fun x hx ↦ pow_ne_zero _ (norm_ne_zero_iff.mpr (hv x hx)))).smul contDiffOn_id
  have hu : ContDiffOn ℝ 1 direction (V : Set (Point n)) :=
    ((contDiffOn_id.norm ℝ hv).inv
      (fun x hx ↦ norm_ne_zero_iff.mpr (hv x hx))).smul contDiffOn_id
  have hp := (((outer n).contDiff.contDiffOn.comp hu (mapsTo_univ _ _)).clm_apply hu)
  constructor
  · apply hi.congr
    intro y hy
    rw [(hq y hy).1, Real.rpow_neg (norm_nonneg _), Real.rpow_two]
    rfl
  · exact (contDiffOn_const.sub (hp.const_smul (2 : ℝ))).congr
      (fun y hy ↦ (hq y hy).2.trans (reflection_dir y))

/-- Lemma 7.4 (lem:exterior-decay). The chain rule and the exterior derivative decay yield the H
estimate in eq:decay-bounds. -/
theorem composed_bound {y : Point n} (hy : y ≠ 0) (hL : 0 < L)
    (hj : j =ᶠ[𝓝 y] inversion)
    (hm : DifferentiableAt ℝ M (j y))
    (hb : ‖fderiv ℝ M (j y)‖ ≤ L * ‖j y‖ ^ (-1 - β)) :
    ‖fderiv ℝ (fun v ↦ M (j v) - 1) y‖ ≤ L * ‖y‖ ^ (β - 1) := by
  have hpos := norm_pos_iff.mpr hy
  have hnorm : ‖j y‖ = ‖y‖⁻¹ := by
    rw [hj.eq_of_nhds, inversion, norm_smul, norm_inv,
      Real.norm_of_nonneg (sq_nonneg _)]
    field_simp
  let q := 1 - (2 * ‖y‖ ^ (-2 : ℝ)) • Matrix.vecMulVec y.ofLp y.ofLp
  have hji := ((differentials hy q rfl).1.congr_of_eventuallyEq hj).differentiableAt
  have hder := (hm.hasFDerivAt.comp y hji.hasFDerivAt).sub_const (1 : Mat n)
  change ‖fderiv ℝ (fun v ↦ (M ∘ j) v - 1) y‖ ≤ _
  rw [hder.fderiv]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  rw [hj.fderiv_eq, (radial_bounds hy q rfl).1]
  refine (mul_le_mul_of_nonneg_right hb (by positivity)).trans ?_
  rw [hnorm, Real.inv_rpow (norm_nonneg _),
    show -1 - β = -(1 + β) by ring, Real.rpow_neg (norm_nonneg _), inv_inv,
    Real.rpow_add hpos, Real.rpow_sub hpos, Real.rpow_one]
  exact le_of_eq (by field_simp)

/-- Lemma 7.4 (lem:exterior-decay). Equations eq:decay-derivative and eq:decay-bounds on the
punctured ball. -/
theorem punctured_estimate (hL : 0 < L) (hc : ContDiffOn ℝ 1 M {x | R < ‖x‖})
    (hm : ∀ x, R < ‖x‖ → ‖M x - 1‖ ≤ L * ‖x‖ ^ (-β) ∧
      ‖fderiv ℝ M x‖ ≤ L * ‖x‖ ^ (-1 - β))
    (hj : MapsTo j (Metric.ball 0 R⁻¹ \ {0}) {x | R < ‖x‖})
    (hq : ∀ y ∈ Metric.ball (0 : Point n) R⁻¹ \ {0},
      j y = ‖y‖ ^ (-2 : ℝ) • y ∧
      Q y = 1 - (2 * ‖y‖ ^ (-2 : ℝ)) • Matrix.vecMulVec y.ofLp y.ofLp)
    (he : ∀ y ∈ Metric.ball (0 : Point n) R⁻¹ \ {0},
      N y = Q y * M (j y) * Q y) :
    ContDiffOn ℝ 1 N (Metric.ball 0 R⁻¹ \ {0}) ∧
    ∀ y ∈ Metric.ball (0 : Point n) R⁻¹ \ {0},
      ‖fderiv ℝ N y‖ ≤ 9 * L * ‖y‖ ^ (β - 1) := by
  let V := Metric.ball (0 : Point n) R⁻¹ \ {0}
  have hV : IsOpen V := Metric.isOpen_ball.sdiff isClosed_singleton
  have hE : IsOpen {x : Point n | R < ‖x‖} := isOpen_lt continuous_const continuous_norm
  obtain ⟨hji, hqi⟩ := regularity (V := V) (fun _ hv ↦ hv.2) hq
  have hmi := hc.comp hji hj
  let H := fun y ↦ M (j y) - 1
  have hH : ContDiffOn ℝ 1 H V := hmi.sub contDiffOn_const
  refine ⟨((hqi.mul hmi).mul hqi).congr he, ?_⟩
  intro y hy
  have hy0 : y ≠ 0 := hy.2
  have hnh := hV.mem_nhds hy
  obtain ⟨hm1, hm2⟩ := hm _ (hj hy)
  obtain ⟨_, _, hB⟩ := exterior_difference hy0 (hq y hy).1 (hq y hy).2 (he y hy) hm1
  have hI : j =ᶠ[𝓝 y] inversion := by
    filter_upwards [hnh] with v hv
    rw [(hq v hv).1, Real.rpow_neg (norm_nonneg _), Real.rpow_two]
    rfl
  have hDH : ‖fderiv ℝ H y‖ ≤ L * ‖y‖ ^ (β - 1) := composed_bound hy0 hL hI
    ((hc.differentiableOn one_ne_zero).differentiableAt (hE.mem_nhds (hj hy))) hm2
  have hDQ : ‖fderiv ℝ Q y‖ ≤ 4 * ‖y‖⁻¹ := reflection_bound hy0 (by
    filter_upwards [hnh] with v hv
    exact (hq v hv).2)
  have hdiff : N =ᶠ[𝓝 y] fun v ↦ (Q * H * Q) v + 1 := by
    filter_upwards [hnh] with v hv
    exact sub_eq_iff_eq_add.mp (exterior_difference (show v ≠ 0 from hv.2)
      (hq v hv).1 (hq v hv).2 (he v hv) (hm _ (hj hv)).1).1
  have hqd := (hqi.differentiableOn one_ne_zero).differentiableAt hnh
  have hhd := (hH.differentiableOn one_ne_zero).differentiableAt hnh
  have hN := (((hqd.mul hhd).mul hqd).hasFDerivAt.add_const (1 : Mat n)).congr_of_eventuallyEq
    hdiff
  rw [hN.fderiv]
  refine (conjugate_bound hqd hhd (reflection_identities hy0 _ (hq y hy).2).2.2).trans ?_
  have hmul := mul_le_mul (mul_le_mul_of_nonneg_left hDQ (by norm_num : (0 : ℝ) ≤ 2))
    hB (norm_nonneg _) (by positivity)
  refine (add_le_add hmul hDH).trans ?_
  rw [Real.rpow_sub (norm_pos_iff.mpr hy0), Real.rpow_one]
  exact le_of_eq (by ring)

#print axioms regularity
#print axioms composed_bound
#print axioms punctured_estimate


end Exterior

/-- Lemma 7.4 (lem:exterior-decay). Metric extension after inversion,
with continuity, definability, positive definiteness, and the annular bound. -/
theorem exterior_decay : ExteriorDecayStatement := by
  intro S n R L β hR hL hβ E M hc hm hm' hdec B V j Q hj hq N hn he
  obtain ⟨hext, hpos⟩ :=
    exterior_decay_extension S n R L β hR hL hβ M hc hm hm' hdec j Q hj hq N hn he
  obtain ⟨hc', hder⟩ := Exterior.punctured_estimate hL hc hdec hj hq he
  exact ⟨hext, hpos, exterior_decay_segment hL hβ N hc' hder⟩

#print axioms exterior_decay

end DefinableGradient
