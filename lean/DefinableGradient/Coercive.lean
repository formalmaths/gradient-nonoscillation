module

public import DefinableGradient.CapBounds
import Mathlib.Analysis.Calculus.FDeriv.WithLp

/-!
# Coercivity of the selected metric cost

Lemma 5.6 uses the inverse bound from Setting 4.1. We derive the
quadratic estimate by weighted Cauchy–Schwarz.
-/

@[expose] public section
noncomputable section
open Set WithLp Matrix
open scoped RealInnerProductSpace Matrix.Norms.L2Operator
namespace DefinableGradient.Bands
open NormalChart Polar

/-- Lemma 5.6 (lem:cap-limits), the graph map of Setting 2.50 is differentiable
on its open base. This includes the case of zero base dimension. -/
theorem graph_diff (C : Normal) {u : Point C.m} (hu : u ∈ C.U) :
    DifferentiableAt ℝ C.P u := by
  have hh := ((C.graph.1.differentiableOn (by norm_num)) _ hu).differentiableAt
    (C.base.1.mem_nhds hu)
  have hd : DifferentiableAt ℝ (fun x ↦ concatenate x (C.h x)) u := by
    apply (differentiableAt_piLp 2).mpr
    intro i
    cases i using Fin.addCases with
    | left j =>
      simp only [concatenate, ofLp_toLp, Fin.append_left]
      exact (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 u j).differentiableAt
    | right j =>
      simp only [concatenate, ofLp_toLp, Fin.append_right]
      exact (differentiableAt_piLp 2).mp hh j
  apply hd.congr_of_eventuallyEq
  filter_upwards [C.base.1.mem_nhds hu] with x hx
  exact C.position.2 x hx

/-- Lemma 5.6 (lem:cap-limits), the first m coordinates of DP are the identity.
Consequently the rectangular Jacobian is injective. -/
theorem graph_injective (C : Normal) {u : Point C.m} (hu : u ∈ C.U) :
    Function.Injective (jacobian C.P u).mulVec := by
  have he (j : Fin C.m) (v : Point C.m) :
      fderiv ℝ C.P u v (j.castAdd C.k.val) = v j := by
    have hd := (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (C.P u) (j.castAdd C.k.val)).comp u
      (graph_diff C hu).hasFDerivAt
    have hv := hd.congr_of_eventuallyEq (f₁ := fun x : Point C.m ↦ x j) (by
      filter_upwards [C.base.1.mem_nhds hu] with x hx
      simp only [Function.comp_apply, C.position.2 x hx, concatenate, ofLp_toLp, Fin.append_left])
    exact DFunLike.congr_fun (hv.unique (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 u j)) v
  intro w z hwz
  have heq : toEuclideanLin (jacobian C.P u) (toLp 2 w) =
      toEuclideanLin (jacobian C.P u) (toLp 2 z) := congrArg (toLp 2) hwz
  simp only [jacobian, LinearEquiv.apply_symm_apply, ContinuousLinearMap.coe_coe] at heq
  funext i
  exact (he i (toLp 2 w)).symm.trans ((congrArg (fun y : Point (dim C.m C.k) ↦
    y (i.castAdd C.k.val)) heq).trans (he i (toLp 2 z)))

/-- Lemma 5.6 (lem:cap-limits). Positive definiteness of the induced base metric. -/
theorem graph_metric_pos (C : Normal) {u : Point C.m} (hu : u ∈ C.U) :
    (C.g u).PosDef := by
  have hM := (C.flow.metric _ (C.position.1 hu)).2
  have hp := hM.conjTranspose_mul_mul_same (graph_injective C hu)
  rw [conjTranspose_eq_transpose_of_trivial] at hp
  rw [C.metric _ hu]
  exact hp

#print axioms graph_diff
#print axioms graph_injective
#print axioms graph_metric_pos

/-- Lemma 5.6 (eq:cap-coercive). An inverse norm bound gives the
quadratic lower bound by weighted Cauchy–Schwarz. -/
theorem inverse_coercive {m : ℕ} {H : ℝ} (G : Mat m) (hp : G.PosDef)
    (hG : ‖G⁻¹‖ ≤ H) (x : Point m) :
    ‖x‖ ^ 2 ≤ H * ⟪x, toEuclideanLin G x⟫ := by
  by_cases hx : x = 0
  · simp [hx]
  have hs : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
  have hrepr (A : Mat m) : ⟪x, toEuclideanLin A x⟫ = x.ofLp ⬝ᵥ (A *ᵥ x.ofLp) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    rfl
  have hdual := Cap.dual_bound G hp x x
  have hx2 : x.ofLp ⬝ᵥ x.ofLp = ‖x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  rw [hx2, abs_of_pos hs, ← hrepr G⁻¹, ← hrepr G] at hdual
  have ha : 0 ≤ ⟪x, toEuclideanLin G⁻¹ x⟫ := by
    rw [hrepr]
    simpa only [star_trivial] using hp.inv.posSemidef.dotProduct_mulVec_nonneg x.ofLp
  have hb : 0 ≤ ⟪x, toEuclideanLin G x⟫ := by
    rw [hrepr]
    simpa only [star_trivial] using hp.posSemidef.dotProduct_mulVec_nonneg x.ofLp
  have hbound : ⟪x, toEuclideanLin G⁻¹ x⟫ ≤ ‖x‖ ^ 2 * H := by
    calc
      _ ≤ ‖x‖ * ‖toEuclideanLin G⁻¹ x‖ := real_inner_le_norm _ _
      _ ≤ ‖x‖ * (H * ‖x‖) := by
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        apply le_trans _ (mul_le_mul_of_nonneg_right hG (norm_nonneg _))
        rw [Matrix.l2_opNorm_def]
        exact (toEuclideanLin G⁻¹).toContinuousLinearMap.le_opNorm x
      _ = _ := by ring
  have hsquare := pow_le_pow_left₀ hs.le hdual 2
  rw [mul_pow, Real.sq_sqrt ha, Real.sq_sqrt hb] at hsquare
  refine le_of_mul_le_mul_left ?_ hs
  rw [← pow_two, ← mul_assoc]
  exact hsquare.trans (mul_le_mul_of_nonneg_right hbound hb)

/-- Lemma 5.6 (eq:cap-coercive), adding the last coordinate with metric one. -/
theorem polar_coercive (D : CapData) {y : Point (D.C.m + 1)}
    (hy : y ∈ D.C.polarDomain) (v : Point (D.C.m + 1)) :
    ‖v‖ ^ 2 ≤ D.C.H * ⟪v, toEuclideanLin (D.L.gbar y) v⟫ := by
  let u := OMinimal.fstCoord D.C.m 1 y
  have hu : u ∈ D.C.U := hy.1
  have hbound : ‖(D.C.g u)⁻¹‖ ≤ D.C.H := by
    have h := D.C.chartBound u hu
    have hδ := (D.C.distance u hu).1.1
    have hn : 0 ≤ D.C.δ u * (‖iteratedFDeriv ℝ 2 D.C.P u‖ + ‖fderiv ℝ D.C.N u‖) :=
      mul_nonneg hδ.le (add_nonneg (norm_nonneg _) (norm_nonneg _))
    linarith only [h, hn, norm_nonneg (D.C.g u), norm_nonneg (D.C.N u),
      norm_nonneg (fderiv ℝ D.C.P u)]
  have hb := inverse_coercive _ (graph_metric_pos D.C.toNormal hu) hbound (Lift.base v)
  have hr := mul_le_mul_of_nonneg_right D.C.bounds.1 (sq_nonneg (Lift.last v))
  rw [one_mul] at hr
  rw [← real_inner_self_eq_norm_sq, ← split_polar v, D.L.metric y hy,
    polar_inner, polar_inner, real_inner_self_eq_norm_sq, mul_add]
  exact add_le_add hb hr

/-- Lemma 5.6 (eq:cap-coercive), the estimate on the two selected vectors
before their compactification. -/
theorem band_coercive (B : Band) : ∀ t ∈ B.O ×ˢ Ioo 0 B.radius,
    ‖concatenate (B.V t) (B.P t)‖ ^ 2 ≤ B.C.H * B.M t := by
  intro t ht
  have hy := B.base.2.2 ht.1
  have ha : B.L.a t.1 ∈ Ioo (0 : ℝ) 1 := by
    rw [B.L.radius _ hy.1]
    exact ⟨hy.1.2, hy.2⟩
  have hscale : 1 ≤ B.L.a t.1 ^ (-2 : ℤ) := by
    rw [_root_.zpow_neg, zpow_ofNat]
    exact (one_le_inv₀ (sq_pos_of_pos ha.1)).mpr (pow_le_one₀ ha.1.le ha.2.le)
  have hH : 1 ≤ B.C.H * B.L.a t.1 ^ (-2 : ℤ) := one_le_mul_of_one_le_of_one_le B.C.bounds.1 hscale
  have hp := mul_le_mul_of_nonneg_right hH (sq_nonneg ‖B.P t‖)
  rw [one_mul, mul_assoc] at hp
  have hnorm : ‖concatenate (B.V t) (B.P t)‖^2 = ‖B.V t‖^2 + ‖B.P t‖^2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_add, EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    simp [concatenate, Fin.append_left, Fin.append_right]
  rw [hnorm, (B.selected t ht).2.1, CapData.cost, mul_add]
  exact add_le_add (polar_coercive _ hy.1 _) hp

#print axioms inverse_coercive
#print axioms polar_coercive
#print axioms band_coercive

end DefinableGradient.Bands
