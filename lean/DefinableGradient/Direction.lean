module

public import DefinableGradient.TimeFilters
import Mathlib.Tactic.Linarith

/-!
# Normalization after positive rescaling

Definitions 2.15, 2.40 and 2.41 and Lemma 2.42 of the definable gradient preprint.
As with time filters, ambient paths are evaluated only on the indicated time sets.
-/

@[expose] public section

noncomputable section
open Set

namespace DefinableGradient.Time

variable {q : ℕ}

/-- Definition 2.15(i) (`def:quotient`). The norm along the path on its domain. -/
def pathNorm (D : Set ℝ) (f : ℝ → Point q) : ↥D → Set.Ici (0 : ℝ) :=
  fun t ↦ ⟨‖f t.val‖, norm_nonneg _⟩

/-- Definition 2.15(ii) (`def:quotient`). The domain excludes the zeros of g. -/
def quotientDomain (D : Set ℝ) (g : ℝ → ℝ) : Set ℝ := D \ g ⁻¹' {0}

/-- Definition 2.15(ii) (`def:quotient`). Ambient formula with the domain
specified separately by `quotientDomain`. -/
def quotientValue (f : ℝ → Point q) (g : ℝ → ℝ) (t : ℝ) : Point q :=
  (g t)⁻¹ • f t

/-- Definition 2.15(ii) (`def:quotient`). The quotient on its exact domain. -/
def pathQuotient (D : Set ℝ) (f : ℝ → Point q) (g : ℝ → ℝ) :
    ↥(quotientDomain D g) → Point q := fun t ↦ quotientValue f g t.val

/-- Definition 2.40 (`def:normalize`). Normalization, including the zero vector. -/
def unitMap (v : Point q) : Point q :=
  (‖v‖ + ({0} : Set (Point q)).indicator (fun _ ↦ (1 : ℝ)) v)⁻¹ • v

/-- Definition 2.41(i) (`def:graph-direction`). On a time filter and a member G. -/
def HasLimitingDirection (𝓓 : Set (Set ℝ)) (G : Set ℝ) (w : ℝ → Point q) : Prop :=
  ∃ e : Point q, ‖e‖ = 1 ∧ ∀ ε : ℝ, 0 < ε →
    ∃ D ∈ 𝓓, D ⊆ G ∧ ∀ t ∈ D, w t ≠ 0 ∧ ‖unitMap (w t) - e‖ < ε

/-- Definition 2.41(ii) (`def:graph-direction`). -/
def NoLimitingDirection (𝓓 : Set (Set ℝ)) (G : Set ℝ) (w : ℝ → Point q) : Prop :=
  ¬HasLimitingDirection 𝓓 G w

/-- Definition 2.40 (`def:normalize`) on nonzero vectors. -/
theorem unitMap_of_ne {v : Point q} (hv : v ≠ 0) : unitMap v = ‖v‖⁻¹ • v := by
  simp [unitMap, hv]

/-- Lemma 2.42 (`lem:direction-scale`). The proposed limit has norm one. -/
theorem norm_unitMap {v : Point q} (hv : v ≠ 0) : ‖unitMap v‖ = 1 := by
  rw [unitMap_of_ne hv, norm_smul, Real.norm_of_nonneg (by positivity)]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)

/-- Lemma 2.42, equation (2.52) (`eq:direction-scale`). Decompose the
difference of normalized vectors and apply the triangle inequality. -/
theorem direction_scale_bound {v w : Point q} (hv : v ≠ 0) (hw : w ≠ 0)
    (a : ℝ) :
    ‖unitMap w - unitMap v‖ ≤ ‖v‖⁻¹ *
      (|‖v‖ - a⁻¹ * ‖w‖| + ‖a⁻¹ • w - v‖) := by
  have hw' : ‖w‖ • unitMap w = w := by
    rw [unitMap_of_ne hw, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hw), one_smul]
  have he : unitMap w - unitMap v =
      ‖v‖⁻¹ • ((‖v‖ - a⁻¹ * ‖w‖) • unitMap w + (a⁻¹ • w - v)) := by
    rw [sub_smul, mul_smul, hw', sub_add_sub_cancel, smul_sub,
      inv_smul_smul₀ (norm_ne_zero_iff.mpr hv), unitMap_of_ne hv]
  rw [he, norm_smul, Real.norm_of_nonneg (by positivity)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_unitMap hw, mul_one, Real.norm_eq_abs]

/-- Lemma 2.42 (`lem:direction-scale`). On the paper's set Hε the scaled
vector cannot vanish and the normalized difference is strictly below ε. -/
theorem direction_scale_pointwise {v w : Point q} (hv : v ≠ 0)
    {a ε : ℝ} (ha : 0 < a) (hε : ε ∈ Ioo (0 : ℝ) 1)
    (h : ‖a⁻¹ • w - v‖ < ε * ‖v‖ / 2) :
    w ≠ 0 ∧ ‖unitMap w - unitMap v‖ < ε := by
  have hv' : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hrev : |‖v‖ - a⁻¹ * ‖w‖| ≤ ‖a⁻¹ • w - v‖ := by
    simpa only [norm_smul, Real.norm_of_nonneg (inv_pos.mpr ha).le, norm_sub_rev v] using
      abs_norm_sub_norm_le v (a⁻¹ • w)
  have hw : w ≠ 0 := by
    intro hw
    rw [hw, norm_zero, mul_zero, sub_zero, abs_of_pos hv'] at hrev
    rw [hw] at h
    linarith [mul_lt_mul_of_pos_right hε.2 hv']
  refine ⟨hw, (direction_scale_bound hv hw a).trans_lt ?_⟩
  rw [inv_mul_lt_iff₀ hv']
  linarith

/-- Lemma 2.42 (`lem:direction-scale`). A positive rescaling with a nonzero
filter limit gives a limiting direction for the unscaled path on J. -/
theorem direction_scale (q : ℕ) (v : Point q) (hv : v ≠ 0)
    (J : Set ℝ) (𝓓 : Set (Set ℝ)) (h𝓓 : IsTimeFilter J 𝓓) (D : Set ℝ) (hD : D ∈ 𝓓)
    (w : ℝ → Point q) (a : ℝ → ℝ) (ha : ∀ t ∈ D, 0 < a t)
    (hlim : HasLimit 𝓓 (quotientDomain D a) (quotientValue w a) v) :
    HasLimitingDirection 𝓓 J w := by
  have hd : quotientDomain D a = D :=
    Subset.antisymm sdiff_subset fun t ht ↦ ⟨ht, (ha t ht).ne'⟩
  rw [hd] at hlim
  let H (ε : ℝ) := {t ∈ D | ‖(a t)⁻¹ • w t - v‖ < ε * ‖v‖ / 2}
  have hH (ε : ℝ) (hε : ε ∈ Ioo (0 : ℝ) 1) : H ε ∈ 𝓓 :=
    hlim _ (div_pos (mul_pos hε.1 (norm_pos_iff.mpr hv)) two_pos)
  have hs (ε : ℝ) (hε : ε ∈ Ioo (0 : ℝ) 1) (t : ℝ) (ht : t ∈ H ε) :
      w t ≠ 0 ∧ ‖unitMap (w t) - unitMap v‖ < ε :=
    direction_scale_pointwise hv (ha t ht.1) hε ht.2
  refine ⟨unitMap v, norm_unitMap hv, ?_⟩
  intro η hη
  let ε := min η (1/2)
  have hε : ε ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_min hη (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩
  refine ⟨H ε, hH ε hε, fun _ ht ↦ h𝓓.domain hD ht.1, ?_⟩
  intro t ht
  exact ⟨(hs ε hε t ht).1, (hs ε hε t ht).2.trans_le (min_le_left _ _)⟩

#print axioms pathNorm
#print axioms quotientDomain
#print axioms quotientValue
#print axioms pathQuotient
#print axioms unitMap
#print axioms HasLimitingDirection
#print axioms NoLimitingDirection
#print axioms unitMap_of_ne
#print axioms norm_unitMap
#print axioms direction_scale_bound
#print axioms direction_scale_pointwise
#print axioms direction_scale

end DefinableGradient.Time
