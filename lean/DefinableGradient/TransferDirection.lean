module

public import DefinableGradient.GraphChart
import DefinableGradient.Rotation
import Mathlib.Tactic.Linarith

/-! # Normalized directions under an invertible linear comparison in Lemma 2.47 -/

@[expose] public section
noncomputable section
open Set Matrix
open scoped Matrix.Norms.L2Operator

namespace DefinableGradient.NormalChart
open Time

variable {k : ℕ} {J : Set ℝ} {𝓓 : Set (Set ℝ)} {w n : ℝ → Point k}

/-- Lemma 2.47 (eq:chart:normalize), the normalized linear map does not
depend on the positive length of its argument. -/
theorem unit_linear (T : Point k →ₗ[ℝ] Point k) (v : Point k) :
    ‖T (unitMap v)‖⁻¹ • T (unitMap v) = unitMap (T v) := by
  by_cases hv : v = 0
  · simp [hv, unitMap]
  rw [unitMap_of_ne hv, map_smul]
  by_cases ht : T v = 0
  · simp [ht, unitMap]
  have hp := inv_pos.mpr (norm_pos_iff.mpr hv)
  rw [unitMap_of_ne ht, norm_smul, Real.norm_of_nonneg hp.le, smul_smul,
    _root_.mul_inv_rev,
    mul_assoc, inv_mul_cancel₀ hp.ne', mul_one]

/-- Lemma 2.47 (eq:chart:normalize), continuity of the normalized linear
map at any point with nonzero image. -/
theorem unit_linear_limit (h𝓓 : IsTimeFilter J 𝓓) (T : Point k →ₗ[ℝ] Point k)
    {e : Point k} (he : T e ≠ 0) (hl : HasLimit 𝓓 J (unitMap ∘ w) e) :
    HasLimit 𝓓 J (unitMap ∘ T ∘ w) (unitMap (T e)) := by
  let f := fun v ↦ ‖T v‖⁻¹ • T v
  have hc : ContinuousAt f e := by
    have ht : ContinuousAt T e := T.toContinuousLinearMap.continuous.continuousAt
    exact (ht.norm.inv₀ (norm_ne_zero_iff.mpr he)).smul ht
  intro ε hε
  obtain ⟨δ, hδ, hd⟩ := Metric.continuousAt_iff.mp hc ε hε
  refine h𝓓.upward (hl δ hδ) ?_ (fun _ h ↦ h.1)
  rintro t ⟨ht, ht'⟩
  have hh := hd (show dist ((unitMap ∘ w) t) e < δ by rwa [dist_eq_norm])
  change dist (‖T (unitMap (w t))‖⁻¹ • T (unitMap (w t))) (‖T e‖⁻¹ • T e) < ε at hh
  rw [unit_linear, ← unitMap_of_ne he, dist_eq_norm] at hh
  exact ⟨ht, hh⟩

/-- Lemma 2.47 (eq:chart:normalize), use the inverse normalized map to
reflect convergence at a unit vector. -/
theorem unit_linear_iff (h𝓓 : IsTimeFilter J 𝓓) (A : Mat k) (hA : A.det ≠ 0)
    {e : Point k} (he : ‖e‖ = 1) :
    HasLimit 𝓓 J (unitMap ∘ w) e ↔
      HasLimit 𝓓 J (unitMap ∘ toEuclideanLin A ∘ w) (unitMap (toEuclideanLin A e)) := by
  let T := toEuclideanLin A
  let B := toEuclideanLin A⁻¹
  have hinv (v : Point k) : B (T v) = v := by
    unfold B T
    rw [← Rotation.act_mul, nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hA), Rotation.act_one]
  have hne : e ≠ 0 := norm_pos_iff.mp (he.symm ▸ one_pos)
  have hte : T e ≠ 0 := by
    intro ht
    apply hne
    rw [← hinv e, ht, map_zero]
  refine ⟨unit_linear_limit h𝓓 T hte, ?_⟩
  intro hl
  have hbe : B (unitMap (T e)) ≠ 0 := by
    rw [unitMap_of_ne hte, map_smul, hinv]
    exact smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hte)) hne
  have hunit : unitMap (B (unitMap (T e))) = e := by
    rw [unitMap_of_ne hbe, unit_linear, hinv, unitMap_of_ne hne, he, inv_one, one_smul]
  have hlim := unit_linear_limit h𝓓 B (w := T ∘ w) hbe hl
  have hc : B ∘ T ∘ w = w := funext fun t ↦ hinv (w t)
  rwa [hunit, hc] at hlim

#print axioms unit_linear
#print axioms unit_linear_limit
#print axioms unit_linear_iff


/-- Lemma 2.47 (eq:chart:normalized), take the relative error small compared
to the reciprocal norm of the inverse. Lemma 2.42 also gives nonvanishing. -/
theorem normalized_error (h𝓓 : IsTimeFilter J 𝓓) (A : Mat k) (hA : A.det ≠ 0)
    (h : ∀ ε : ℝ, 0 < ε → {t ∈ J | ‖n t - toEuclideanLin A (w t)‖ ≤ ε * ‖w t‖} ∈ 𝓓)
    (hw : {t ∈ J | w t ≠ 0} ∈ 𝓓) (ε : ℝ) (hε : 0 < ε) :
    {t ∈ J | w t ≠ 0 ∧ n t ≠ 0 ∧
      ‖unitMap (n t) - unitMap (toEuclideanLin A (w t))‖ < ε} ∈ 𝓓 := by
  let T := toEuclideanLin A
  let B := (toEuclideanLin A⁻¹).toContinuousLinearMap
  let K := ‖B‖ + 1
  have hK : 0 < K := by unfold K; positivity
  have hbound (v : Point k) : ‖v‖ ≤ K * ‖T v‖ := by
    have hinv : B (T v) = v := by
      change toEuclideanLin A⁻¹ (toEuclideanLin A v) = v
      rw [← Rotation.act_mul, nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hA), Rotation.act_one]
    have hB := B.le_opNorm (T v)
    rw [hinv] at hB
    exact hB.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (norm_nonneg _))
  let r := min ε (1 / 2)
  have hr : r ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_min hε (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩
  have hδ : 0 < r / 4 / K := div_pos (div_pos hr.1 (by norm_num)) hK
  refine h𝓓.upward (h𝓓.inter hw (h _ hδ)) ?_ (fun _ ht ↦ ht.1)
  rintro t ⟨⟨ht, hne⟩, _, herr⟩
  have htw : 0 < ‖T (w t)‖ :=
    pos_of_mul_pos_right ((norm_pos_iff.mpr hne).trans_le (hbound _)) hK.le
  have hsmall : ‖(1 : ℝ)⁻¹ • n t - T (w t)‖ < r * ‖T (w t)‖ / 2 := by
    rw [inv_one, one_smul]
    apply herr.trans_lt
    refine (mul_le_mul_of_nonneg_left (hbound _) hδ.le).trans_lt ?_
    rw [← mul_assoc, div_mul_cancel₀ _ hK.ne']
    linarith only [mul_pos hr.1 htw]
  obtain ⟨hn, hdir⟩ := direction_scale_pointwise (norm_pos_iff.mp htw) one_pos hr hsmall
  exact ⟨ht, hne, hn, hdir.trans_le (min_le_left _ _)⟩

/-- Lemma 2.47(xii) (nri:s2:chart, eq:chart:normalize), transfer in both
directions by continuity of the normalized maps for A and its inverse. -/
theorem normalized_transfer (h𝓓 : IsTimeFilter J 𝓓) (A : Mat k) (hA : A.det ≠ 0)
    (h : ∀ ε : ℝ, 0 < ε → {t ∈ J | ‖n t - toEuclideanLin A (w t)‖ ≤ ε * ‖w t‖} ∈ 𝓓) :
    ∀ e : Point k, ‖e‖ = 1 → {t ∈ J | w t ≠ 0} ∈ 𝓓 →
      (HasLimit 𝓓 J (unitMap ∘ w) e ↔
        HasLimit 𝓓 J (unitMap ∘ n) (unitMap (toEuclideanLin A e))) := by
  intro e he hw
  rw [unit_linear_iff h𝓓 A hA he]
  constructor
  · intro hl ε hε
    refine h𝓓.upward (h𝓓.inter (hl _ (half_pos hε))
      (normalized_error h𝓓 A hA h hw _ (half_pos hε))) ?_ (fun _ ht ↦ ht.1)
    rintro t ⟨⟨ht, ht'⟩, _, _, _, herr⟩
    exact ⟨ht, (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans_lt
      ((add_lt_add herr ht').trans_eq (add_halves ε))⟩
  · intro hl ε hε
    refine h𝓓.upward (h𝓓.inter (hl _ (half_pos hε))
      (normalized_error h𝓓 A hA h hw _ (half_pos hε))) ?_ (fun _ ht ↦ ht.1)
    rintro t ⟨⟨ht, ht'⟩, _, _, _, herr⟩
    rw [norm_sub_rev] at herr
    exact ⟨ht, (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans_lt
      ((add_lt_add herr ht').trans_eq (add_halves ε))⟩

#print axioms normalized_error
#print axioms normalized_transfer

end DefinableGradient.NormalChart
