module

public import DefinableGradient.TransferDirection
public import DefinableGradient.TransferError

/-! # Transfer of normalized directions on the exact visit set -/

@[expose] public section
noncomputable section
open Set Matrix
open scoped Matrix.Norms.L2Operator
namespace DefinableGradient.NormalChart
open Time
variable {k : ℕ+} {J D : Set ℝ} {𝓓 : Set (Set ℝ)} {w n : ℝ → Point k}

/-- Lemma 2.47 (eq:chart:normalized), the elementary normalization
inequality for two nonzero vectors, using the reverse triangle inequality. -/
theorem unit_difference_bound {v w : Point k} (hv : v ≠ 0) (hw : w ≠ 0) :
    ‖unitMap w - unitMap v‖ ≤ 2 * ‖v‖⁻¹ * ‖w-v‖ := by
  have h := direction_scale_bound hv hw 1
  simp only [inv_one,one_mul,one_smul] at h
  have hr : |‖v‖ - ‖w‖| ≤ ‖w-v‖ := by simpa only [norm_sub_rev v] using abs_norm_sub_norm_le v w
  calc
    _ ≤ _ := h
    _ ≤ ‖v‖⁻¹ * (‖w-v‖ + ‖w-v‖) :=
      mul_le_mul_of_nonneg_left (add_le_add hr le_rfl) (inv_nonneg.mpr (norm_nonneg _))
    _ = _ := by ring

/-- Lemma 2.47 (eq:chart:normalized), use the zero-test equivalence on
the visits, the inverse bound for A, and the preceding normalization inequality. -/
theorem normalized_on_visits (ht : IsTimeFilter J 𝓓) (hD : D ∈ 𝓓)
    (hzero : ∀ t ∈ D, n t = 0 ↔ w t = 0) (A : Mat k) (hA : A.det ≠ 0)
    (h : ∀ ε : ℝ, 0 < ε → {t ∈ J | ‖n t - chartAction A (w t)‖ ≤ ε * ‖w t‖} ∈ 𝓓)
    (hw : {t ∈ J | w t ≠ 0} ∈ 𝓓) (ε : ℝ) (hε : 0 < ε) :
    {t ∈ D | w t ≠ 0 ∧ ‖unitMap (n t) - unitMap (chartAction A (w t))‖ < ε} ∈ 𝓓 := by
  let K := ‖A⁻¹‖ + 1
  have hK : 0 < K := by unfold K; positivity
  have hinv (v : Point k) : ‖v‖ ≤ K * ‖chartAction A v‖ := by
    have hid : chartAction A⁻¹ (chartAction A v) = v := by
      change toEuclideanLin A⁻¹ (toEuclideanLin A v) = v
      rw [← Rotation.act_mul, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hA),Rotation.act_one]
    exact (congrArg norm hid.symm).le.trans ((chart_action_bound A⁻¹ _).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)))
  let δ := ε / (4*K)
  have hδ : 0 < δ := div_pos hε (by positivity)
  refine ht.upward (ht.inter hD (ht.inter hw (h δ hδ))) ?_ (fun _ hh ↦ ht.domain hD hh.1)
  rintro t ⟨htD,⟨_,hwn⟩,_,herr⟩
  let v := chartAction A (w t)
  have hn : n t ≠ 0 := fun h₀ ↦ hwn ((hzero t htD).mp h₀)
  have hv : 0 < ‖v‖ := pos_of_mul_pos_right ((norm_pos_iff.mpr hwn).trans_le (hinv _)) hK.le
  refine ⟨htD,hwn,(unit_difference_bound (norm_pos_iff.mp hv) hn).trans_lt ?_⟩
  have hb : ‖n t - v‖ ≤ δ * (K * ‖v‖) := herr.trans
    (mul_le_mul_of_nonneg_left (hinv _) hδ.le)
  calc
    _ ≤ 2 * ‖v‖⁻¹ * (δ * (K * ‖v‖)) := mul_le_mul_of_nonneg_left hb (by positivity)
    _ = ε / 2 := by dsimp [δ]; field_simp; ring
    _ < ε := half_lt_self hε

/-- Lemma 2.47 (eq:chart:normalize), apply continuity of the normalized
invertible linear map and its inverse, using the common estimates on the visits. -/
theorem normalized_from_visits (ht : IsTimeFilter J 𝓓) (A : Mat k) (hA : A.det ≠ 0)
    (hs : ∀ ε > (0 : ℝ), {t ∈ D | w t ≠ 0 ∧
      ‖unitMap (n t) - unitMap (chartAction A (w t))‖ < ε} ∈ 𝓓)
    (e : Point k) (he : ‖e‖ = 1) :
    HasLimit 𝓓 J (unitMap ∘ w) e ↔ HasLimit 𝓓 J (unitMap ∘ n) (unitMap (chartAction A e)) := by
  rw [unit_linear_iff ht A hA he]
  constructor
  · intro hl ε hε
    refine ht.upward (ht.inter (hl _ (half_pos hε)) (hs _ (half_pos hε))) ?_ (fun _ h ↦ h.1)
    rintro t ⟨⟨hj,hl⟩,_,_,herr⟩
    exact ⟨hj,(norm_sub_le_norm_sub_add_norm_sub _ _ _).trans_lt
      ((add_lt_add herr hl).trans_eq (add_halves ε))⟩
  · intro hl ε hε
    refine ht.upward (ht.inter (hl _ (half_pos hε)) (hs _ (half_pos hε))) ?_ (fun _ h ↦ h.1)
    rintro t ⟨⟨hj,hl⟩,_,_,herr⟩
    rw [norm_sub_rev] at herr
    exact ⟨hj,(norm_sub_le_norm_sub_add_norm_sub _ _ _).trans_lt
      ((add_lt_add herr hl).trans_eq (add_halves ε))⟩

#print axioms unit_difference_bound
#print axioms normalized_on_visits
#print axioms normalized_from_visits
end DefinableGradient.NormalChart
