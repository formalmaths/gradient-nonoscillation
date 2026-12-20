module

public import DefinableGradient.Reference
import Mathlib.Analysis.Calculus.Deriv.Comp

/-! # Orthogonal changes of coordinates -/

@[expose] public section
noncomputable section
open Set Matrix InnerProductSpace
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Rotation
variable {n : ℕ} {A B : Mat n} (R : Point n ≃ₗᵢ[ℝ] Point n)

/-- Lemma 2.49 (lem:rotate), action of the product of two matrices. -/
theorem act_mul (A B : Mat n) (x : Point n) :
    toEuclideanLin (A * B) x = toEuclideanLin A (toEuclideanLin B x) := by
  apply WithLp.ofLp_injective
  exact (mulVec_mulVec x.ofLp A B).symm

/-- Lemma 2.49 (lem:rotate), action of the identity. -/
theorem act_one (x : Point n) : toEuclideanLin (1 : Mat n) x = x := by
  apply WithLp.ofLp_injective
  exact one_mulVec x.ofLp

/-- Lemma 2.49 (lem:rotate), the metric equality in eq:rotate-metric. -/
theorem norm_eq (h : ∀ w, toEuclideanLin B (R w) = R (toEuclideanLin A w)) :
    ‖B‖ = ‖A‖ := by
  rw [matrix_norm_eq, matrix_norm_eq]
  congr 1
  ext t
  constructor
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨w, rfl⟩ := R.surjective v
    exact ⟨w, by simpa using hv, by simp only [h, R.norm_map]⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨R v, by simpa using hv, by simp only [h, R.norm_map]⟩

/-- Lemma 2.49 (lem:rotate), inverse metric in eq:rotate-gradient. -/
theorem inverse (hp : A.PosDef) (h : ∀ w, toEuclideanLin B (R w) = R (toEuclideanLin A w))
    (w : Point n) : toEuclideanLin B⁻¹ (R w) = R (toEuclideanLin A⁻¹ w) := by
  let C : Mat n := toEuclideanLin.symm (R.toLinearEquiv.toLinearMap.comp
    ((toEuclideanLin A⁻¹).comp R.symm.toLinearEquiv.toLinearMap))
  have hc (v : Point n) : toEuclideanLin C (R v) = R (toEuclideanLin A⁻¹ v) := by
    simp [C]
  have he : B * C = 1 := by
    apply toEuclideanLin.injective
    apply LinearMap.ext
    intro v
    obtain ⟨u, rfl⟩ := R.surjective v
    rw [act_mul, hc, h, ← act_mul, mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hp.det_pos.ne'),
      act_one, act_one]
  rw [inv_eq_right_inv he, hc]

/-- Lemma 2.49 (lem:rotate), gradient in eq:rotate-gradient. -/
theorem gradient_eq {F G : Point n → ℝ} {U : Set (Point n)} {x : Point n}
    (ho : IsOpen U) (hx : x ∈ U) (hf : DifferentiableAt ℝ F x)
    (hg : ∀ y ∈ R '' U, G y = F (R.symm y)) :
    gradient G (R x) = R (gradient F x) := by
  apply HasGradientAt.gradient
  change HasFDerivAt G (toDual ℝ _ (R (gradient F x))) (R x)
  have hF := hf.hasGradientAt.hasFDerivAt
  have he : HasFDerivAt F (toDual ℝ _ (gradient F x)) (R.symm (R x)) := by
    rw [R.symm_apply_apply]
    exact hF
  have hh := he.comp (R x) R.symm.hasFDerivAt
  have hlin : (toDual ℝ _ (gradient F x)).comp
      R.symm.toContinuousLinearEquiv.toContinuousLinearMap = toDual ℝ _ (R (gradient F x)) := by
    apply ContinuousLinearMap.ext
    intro y
    obtain ⟨w, rfl⟩ := R.surjective y
    change ⟪gradient F x, R.symm (R w)⟫ = ⟪R (gradient F x), R w⟫
    rw [R.symm_apply_apply, R.inner_map_map]
  rw [← hlin]
  apply hh.congr_of_eventuallyEq
  have hopen : IsOpen (R '' U) := R.toHomeomorph.isOpenMap U ho
  filter_upwards [hopen.mem_nhds (mem_image_of_mem R hx)] with y hy using hg y hy

/-- Lemma 2.49 (lem:rotate). The matrix conjugation equality is expressed by
its action on all vectors R w. R is a linear orthogonal equivalence. -/
theorem rotate (S : OMinimal) (d : ℕ+) (L ε : ℝ) (β : ℚ)
    (M : Point d → Mat d) (Ω : Set (Point d)) (F : Point d → ℝ)
    (X : Point d → Point d) (J : Set ℝ) (x : ℝ → Point d)
    (flow : LocalFlow S d L ε β M Ω F X J x)
    (R : Point d ≃ₗᵢ[ℝ] Point d) (y : ℝ → Point d) (_hy : MapsTo y J (R '' Ω))
    (hy : ∀ t ∈ J, y t = R (x t)) (G : Point d → ℝ)
    (hg : ∀ z ∈ R '' Ω, G z = F (R.symm z)) (N : Point d → Mat d)
    (hn : ∀ z ∈ Metric.ball (0 : Point d) ε, ∀ w,
      toEuclideanLin (N z) (R w) = R (toEuclideanLin (M (R.symm z)) w)) :
    AnnularBound (d := d) (U := Metric.ball 0 ε) (fun z ↦ N z.val) 0 L ε β ∧
    (∀ t ∈ J, HasDerivAt y (-metricGradient N G (y t)) t) ∧
    (∀ A : Set (Point d), J ∩ y ⁻¹' (R '' A) = J ∩ x ⁻¹' A) := by
  refine ⟨?_, ?_, ?_⟩
  · intro z w hz hε hw
    have he : ‖N z.val - N w.val‖ = ‖M (R.symm z.val) - M (R.symm w.val)‖ := by
      apply norm_eq R
      intro a
      rw [map_sub, LinearMap.sub_apply, hn _ z.property, hn _ w.property, ← map_sub,
        map_sub toEuclideanLin, LinearMap.sub_apply]
    have hz' : R.symm z.val ∈ Metric.ball (0 : Point d) ε := by
      simpa only [Metric.mem_ball, dist_zero_right, R.symm.norm_map] using z.property
    have hw' : R.symm w.val ∈ Metric.ball (0 : Point d) ε := by
      simpa only [Metric.mem_ball, dist_zero_right, R.symm.norm_map] using w.property
    rw [he]
    have hdist : ‖R.symm z.val - R.symm w.val‖ = ‖z.val - w.val‖ := by
      rw [← map_sub, R.symm.norm_map]
    simpa only [sub_zero, R.symm.norm_map, hdist] using
      flow.annular ⟨_, hz'⟩ ⟨_, hw'⟩ (by simpa using hz) (by simpa using hε)
        (by simpa only [sub_zero, R.symm.norm_map, hdist] using hw)
  · intro t ht
    have hx := flow.range ht
    have hball : R (x t) ∈ Metric.ball (0 : Point d) ε := by simpa using flow.domain hx
    have hpos := (flow.metric _ (flow.domain hx)).2
    have hconj := hn _ hball
    rw [R.symm_apply_apply] at hconj
    have hgrad := gradient_eq R flow.openDomain hx
      ((flow.regular.differentiableOn one_ne_zero _ hx).differentiableAt
        (flow.openDomain.mem_nhds hx)) hg
    have hder : HasDerivAt y (R (X (x t))) t := by
      apply (R.hasFDerivAt.comp_hasDerivAt t (flow.flow t ht)).congr_of_eventuallyEq
      filter_upwards [flow.interval.2.1.mem_nhds ht] with s hs using hy s hs
    rw [flow.field _ hx, map_neg] at hder
    rw [hy t ht]
    unfold metricGradient
    rw [hgrad, inverse R hpos hconj]
    exact hder
  · intro A
    ext t
    constructor
    · rintro ⟨ht, a, ha, he⟩
      rw [hy t ht] at he
      exact ⟨ht, show x t ∈ A from R.injective he ▸ ha⟩
    · exact fun ht ↦ ⟨ht.1, _, ht.2, (hy _ ht.1).symm⟩

#print axioms act_mul
#print axioms act_one
#print axioms norm_eq
#print axioms inverse
#print axioms gradient_eq
#print axioms rotate
end DefinableGradient.Rotation
