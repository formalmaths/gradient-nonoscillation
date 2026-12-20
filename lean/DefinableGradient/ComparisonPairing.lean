module

public import DefinableGradient.ComparisonKoszul

/-! # The four-term estimate for the Christoffel correction -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Lift.Comparison
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open WithLp InnerProductSpace Sample
variable (C : DataLift) {b c w : Point C.m} {y z v : Point (C.m + 1)}
    {G : Set (Point C.m)} {Λ : ℝ}
    {E : Point C.m → Mat (C.m + 1)} {L : Point (C.m + 1) → Mat (C.m + 1)}
    {j : Fin (C.m + 1)}

/-- Lemma 4.12 (nri:rows, eq:lift-correction). Test the four terms of the
Koszul formula by ξ, with the second derivative evaluated in the order c,w. -/
theorem pairing (hΛ : 1 ≤ Λ)
    (hm : ∀ b ∈ C.W, max ‖fderiv ℝ C.P b‖ (max ‖C.M (C.P b)‖ ‖(C.g b)⁻¹‖) ≤ Λ ∧
      ‖fderiv ℝ (C.M ∘ C.P) b‖ ≤ Λ * ‖b‖ ^ ((C.β : ℝ) - 1))
    (hb : b ∈ C.W) (w c ξ : Point C.m) :
    |⟪ξ,toEuclideanLin (C.g b) (correction C.g b w c)⟫| ≤
      ‖ξ‖ * (Λ^3 * ‖w‖ * (‖fderiv ℝ (fderiv ℝ C.P) b c‖ +
        3 * ‖b‖ ^ ((C.β : ℝ) - 1) * ‖c‖ / 2)) := by
  let P := fderiv ℝ C.P b
  let H := fderiv ℝ (fderiv ℝ C.P) b c
  let d := fderiv ℝ (C.M ∘ C.P) b
  let χ := ‖b‖ ^ ((C.β : ℝ) - 1)
  have hΛ' := zero_lt_one.trans_le hΛ
  have hu := C.window.1.1 hb
  have hp := (Barrier.NoReturn.position C.toNormal).1.contDiffAt (C.base.1.mem_nhds hu)
  obtain ⟨h₁,h₂⟩ := hm b hb
  rw [max_le_iff,max_le_iff] at h₁
  have hP (x : Point C.m) : ‖P x‖ ≤ Λ * ‖x‖ :=
    (P.le_opNorm x).trans (mul_le_mul_of_nonneg_right h₁.1 (norm_nonneg _))
  have hd (x : Point C.m) : ‖d x‖ ≤ Λ * χ * ‖x‖ :=
    (d.le_opNorm x).trans (mul_le_mul_of_nonneg_right h₂ (norm_nonneg _))
  have he := koszul C hu w c ξ
  dsimp only at he
  rw [(hp.isSymmSndFDerivAt (by simp)).eq w c] at he
  have h := congrArg abs he
  rw [abs_mul,abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h
  have h₃ := h.le.trans ((abs_sub _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add le_rfl
        (Freezing.pairing (hP ξ) (hd w) (hP c))))
      (Freezing.pairing (hP ξ) (hd c) (hP w))))
    (Freezing.pairing (hP w) (hd ξ) (hP c))))
  rw [abs_mul,abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h₃
  have h₄ := Freezing.pairing (hP ξ) h₁.2.1 (H.le_opNorm w)
  have h₅ : (Λ * ‖ξ‖) * (Λ * (‖H‖ * ‖w‖)) ≤ ‖ξ‖ * Λ^3 * ‖H‖ * ‖w‖ := by
    calc
      _ = ‖ξ‖ * Λ^2 * ‖H‖ * ‖w‖ := by ring
      _ ≤ _ := by gcongr; norm_num
  change _ ≤ ‖ξ‖ * (Λ^3 * ‖w‖ * (‖H‖ + 3 * χ * ‖c‖ / 2))
  linarith only [h₃,h₄.trans h₅]

/-- Lemma 4.12 (nri:rows, eq:lift-correction). Take the norm by duality and
apply the inverse metric with the fourth factor Λ. -/
theorem correction_bound (hΛ : 1 ≤ Λ)
    (hm : ∀ b ∈ C.W, max ‖fderiv ℝ C.P b‖ (max ‖C.M (C.P b)‖ ‖(C.g b)⁻¹‖) ≤ Λ ∧
      ‖fderiv ℝ (C.M ∘ C.P) b‖ ≤ Λ * ‖b‖ ^ ((C.β : ℝ) - 1))
    (hb : b ∈ C.W) (w c : Point C.m) :
    ‖correction C.g b w c‖ ≤ Λ^4 * ‖w‖ * (‖fderiv ℝ (fderiv ℝ C.P) b c‖ +
        3 * ‖b‖ ^ ((C.β : ℝ) - 1) * ‖c‖ / 2) := by
  let q := toEuclideanLin (C.g b) (correction C.g b w c)
  have hp := zero_lt_one.trans_le hΛ
  have hi := (max_le_iff.mp (max_le_iff.mp (hm b hb).1).2).2
  have hg : ‖q‖ ≤ Λ^3 * ‖w‖ * (‖fderiv ℝ (fderiv ℝ C.P) b c‖ +
        3 * ‖b‖ ^ ((C.β : ℝ) - 1) * ‖c‖ / 2) := by
    by_cases hq : q = 0
    · rw [hq,norm_zero]; positivity
    have h := pairing C hΛ hm hb w c q
    change |⟪q,q⟫| ≤ _ at h
    rw [real_inner_self_eq_norm_sq,abs_of_nonneg (sq_nonneg _),sq] at h
    exact le_of_mul_le_mul_left h (norm_pos_iff.mpr hq)
  have h : ‖toEuclideanLin (C.g b)⁻¹ q‖ ≤ Λ * ‖q‖ := Freezing.action hi q
  have hd := isUnit_iff_ne_zero.mpr
    (Bands.graph_metric_pos C.toNormal (C.window.1.1 hb)).det_pos.ne'
  have he : toEuclideanLin (C.g b)⁻¹ q = correction C.g b w c := by
    unfold q
    rw [← Rotation.act_mul,nonsing_inv_mul _ hd,Rotation.act_one]
  rw [he] at h
  refine (h.trans (mul_le_mul_of_nonneg_left hg hp.le)).trans_eq ?_
  ring

#print axioms pairing
#print axioms correction_bound

end DefinableGradient.Lift.Comparison
