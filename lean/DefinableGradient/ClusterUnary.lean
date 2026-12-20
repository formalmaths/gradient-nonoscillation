module

public import DefinableGradient.UnaryLimit
import Mathlib.Tactic.Linarith

/-!
# Control of the unary selection in Lemma 7.2

Apply Lemma 2.54 to the bounded selection and restrict to an interval
where membership in the level set and all derivative signs have stabilized.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace DefinableGradient.Cluster

/-- Lemma 7.2 (lem:open-cluster), a finite union of convex sets is constant
in membership on some interval to the right of zero. -/
theorem stable_membership {A : Set ℝ} (ha : FiniteConvexUnion A) :
    ∃ b > (0 : ℝ), Disjoint (Ioo 0 b) A ∨ Ioo 0 b ⊆ A := by
  by_cases he : ∃ᶠ t in 𝓝[>] (0 : ℝ), t ∈ A
  · obtain ⟨b, hb, h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (Unary.right_interval ha he)
    exact ⟨b, hb, Or.inr h⟩
  · obtain ⟨b, hb, h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (not_frequently.mp he)
    exact ⟨b, hb, Or.inl (disjoint_left.mpr fun _ ht ↦ h ht)⟩

/-- Lemma 7.2 (lem:open-cluster), eq:cluster-unary. Apply the one-dimensional
condition of o-minimality to the nonpositive sublevel of the derivative. -/
theorem derivative_sign (S : OMinimal) (f : ℝ → ℝ)
    (hf : S.DefScalar (singletonCoord '' Icc (0 : ℝ) 1) (fun x ↦ f (x 0))) :
    ∃ c : ℝ, ∀ᶠ u in 𝓝[>] (0 : ℝ), c * deriv f u = |deriv f u| := by
  obtain ⟨s, hs, h | h⟩ := stable_membership (Arc.sublevel S _ (Arc.deriv_def S f hf) 0)
  · refine ⟨1, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT hs, Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)]
      with u hu hu'
    have hpos : 0 < deriv f u := lt_of_not_ge fun hle ↦
      disjoint_left.mp h hu ⟨Ioo_subset_Icc_self hu', hle⟩
    rw [one_mul, abs_of_pos hpos]
  · refine ⟨-1, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT hs] with u hu
    rw [neg_one_mul, abs_of_nonpos (h hu).2]

/-- Lemma 7.2 (lem:open-cluster), eq:cluster-unary. A common signed
representation of absolute values gives the pairwise product inequality. -/
theorem common_sign_product {c x y : ℝ} (hx : c * x = |x|) (hy : c * y = |y|) :
    0 ≤ x * y := by
  by_cases hc : c = 0
  · have he : x = 0 := abs_eq_zero.mp (by rw [← hx, hc, zero_mul])
    simp [he]
  have hp := mul_nonneg (show 0 ≤ c * x by rw [hx]; exact abs_nonneg _)
    (show 0 ≤ c * y by rw [hy]; exact abs_nonneg _)
  rw [mul_mul_mul_comm] at hp
  exact nonneg_of_mul_nonneg_right hp (mul_self_pos.mpr hc)

/-- Lemma 7.2 (lem:open-cluster), eq:cluster-unary. Choose one interval
for the membership dichotomy, smoothness, derivative estimate and the
signs of every component. Retain the limit at zero from Lemma 2.54. -/
theorem unary_control (S : OMinimal) {n : ℕ+} {A : Set ℝ} (ha : FiniteConvexUnion A)
    (σ : ℝ → Point n) (hbd : Bornology.IsBounded (σ '' Ioo 0 1))
    (hσ : S.DefMap (singletonCoord '' Ioo (0 : ℝ) 1) (fun z ↦ σ (z 0))) :
    ∃ b ∈ Ioo (0 : ℝ) 1, ∃ l : Point n, ∃ c : Fin n → ℝ,
      Tendsto σ (𝓝[>] 0) (𝓝 l) ∧ (Disjoint (Ioo 0 b) A ∨ Ioo 0 b ⊆ A) ∧
      ContDiffOn ℝ 1 σ (Ioo 0 b) ∧ (∀ u ∈ Ioo 0 b, u * ‖deriv σ u‖ ≤ 1 / 2) ∧
      ∀ i, ∀ u ∈ Ioo 0 b, c i * deriv σ u i = |deriv σ u i| := by
  let v := fun u : ℝ ↦ u • σ u
  obtain ⟨r, hr, l, hc, ht⟩ :=
    Unary.unary_limit S n 1 zero_lt_one σ hbd hσ v (fun _ _ ↦ rfl)
  have hl : Tendsto σ (𝓝[>] 0) (𝓝 l) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [ht.eventually_lt_const hε, self_mem_nhdsWithin] with u hu hu'
    rw [dist_eq_norm]
    have hn := mul_nonneg (show 0 < u from hu').le (norm_nonneg (deriv σ u))
    exact lt_of_le_of_lt ((le_add_of_nonneg_right hn).trans
      (le_add_of_nonneg_right (norm_nonneg _))) hu
  have hsmall : ∀ᶠ u in 𝓝[>] (0 : ℝ), u * ‖deriv σ u‖ ≤ 1 / 2 := by
    filter_upwards [ht.eventually_lt_const (show (0 : ℝ) < 1 / 2 by norm_num)] with u hu
    exact ((le_add_of_nonneg_left (norm_nonneg _)).trans
      (le_add_of_nonneg_right (norm_nonneg _))).trans hu.le
  obtain ⟨f, hf, he⟩ := Unary.extend_coords S σ hσ
  choose c hsign using fun i ↦ derivative_sign S (f i) (hf i)
  have hsigns : ∀ᶠ u in 𝓝[>] (0 : ℝ), ∀ i, c i * deriv (f i) u = |deriv (f i) u| :=
    eventually_all.mpr hsign
  obtain ⟨s, hs, hA⟩ := stable_membership ha
  obtain ⟨t, ht', hall⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hsmall.and hsigns)
  let b := min r (min s t)
  have hbr : b ≤ r := min_le_left _ _
  have hbs : b ≤ s := (min_le_right _ _).trans (min_le_left _ _)
  have hbt : b ≤ t := (min_le_right _ _).trans (min_le_right _ _)
  have hsub : Ioo 0 b ⊆ Ioo 0 s := Ioo_subset_Ioo le_rfl hbs
  have hreg := hc.mono (Ioo_subset_Ioo le_rfl hbr)
  refine ⟨b, ⟨lt_min hr.1 (lt_min hs ht'), hbr.trans_lt hr.2⟩, l, c, hl,
    hA.imp (fun h ↦ h.mono_left hsub) (fun h ↦ hsub.trans h), hreg,
    fun u hu ↦ (hall (Ioo_subset_Ioo le_rfl hbt hu)).1, ?_⟩
  intro i u hu
  have heq : EqOn (f i) (fun x ↦ σ x i) (Ioo 0 b) := by
    intro x hx
    apply he i x
    rw [min_self]
    exact ⟨hx.1, hx.2.trans (hbr.trans_lt hr.2)⟩
  have hd := (hreg.differentiableOn one_ne_zero u hu).differentiableAt (isOpen_Ioo.mem_nhds hu)
  have h := (hall (Ioo_subset_Ioo le_rfl hbt hu)).2 i
  rwa [heq.deriv isOpen_Ioo hu, Unary.deriv_coords σ hd i] at h

#print axioms stable_membership
#print axioms derivative_sign
#print axioms common_sign_product
#print axioms unary_control

end DefinableGradient.Cluster
