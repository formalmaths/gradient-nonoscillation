module

public import DefinableGradient.WorkOrderClippedSum

/-! # Uniform endpoint error of the clipped work -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Levels.WorkOrder
open Matrix OMinimal Formula Minimum NormalChart

variable {m r : ℕ} {V : Set (Point m)} {f : Fin r → Point m × ℝ → ℝ}
    {s t δ M : ℝ} {z : ℝ → Point m} {ξ : Fin r → ℝ → ℝ}

/-- Theorem 3.32 (nri:tilted:order, eq:work-clipped).
Clipping a label moves it by at most δ. -/
theorem clip_distance (hd : δ ∈ Ioo (0 : ℝ) (1 / 2)) {u : ℝ} (hu : u ∈ Icc 0 1) :
    |clip δ u - u| ≤ δ := by
  have h := (clip_data hd).2 u
  rcases le_or_gt u δ with h₁|h₁
  · rw [h.2.1 h₁,abs_of_nonneg (sub_nonneg.mpr h₁)]
    exact sub_le_self _ hu.1
  rcases le_or_gt (1 - δ) u with h₂|h₂
  · rw [h.2.2.1 h₂,abs_of_nonpos (sub_nonpos.mpr h₂)]
    linarith [hu.2]
  rw [h.2.2.2 ⟨h₁,h₂⟩,sub_self,abs_zero]
  exact hd.1.le

/-- Theorem 3.32 (nri:tilted:order, before eq:work-recovered).
One error of Mδ at each end of a primitive. -/
theorem band_error {S : OMinimal} {g : Point m × ℝ → ℝ}
    (hd : δ ∈ Ioo (0 : ℝ) (1 / 2)) (hM : 1 ≤ M) (hg : Density S V M g)
    {y : Point m} (hy : y ∈ V) {u : ℝ} (hu : u ∈ Icc 0 1) :
    |integral g δ (y,clip δ u) - primitive g y u| ≤ 2 * M * δ := by
  have hv := ((clip_data hd).2 u).1
  have hv' : clip δ u ∈ Icc 0 1 :=
    ⟨hd.1.le.trans hv.1,hv.2.trans (sub_le_self 1 hd.1.le)⟩
  have hd' : δ ∈ Icc (0 : ℝ) 1 := ⟨hd.1.le,hd.2.le.trans (by norm_num)⟩
  have hi (a b : ℝ) (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a ≤ b) :
      IntervalIntegrable (fun v ↦ g (y,v)) volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mpr
      ((WorkPrimitive.integrable hg hy).mono_set (Ioo_subset_Ioo ha hb))
  have he : integral g δ (y,clip δ u) = primitive g y (clip δ u) - primitive g y δ := by
    rw [eq_sub_iff_add_eq,add_comm]
    exact intervalIntegral.integral_add_adjacent_intervals (hi _ _ le_rfl hd'.2 hd'.1)
      (hi _ _ hd'.1 hv'.2 hv.1)
  have h := WorkPrimitive.increments (D := Function.uncurry (primitive g)) hg
    (fun _ _ _ _ ↦ rfl) y hy
  have h₀ : primitive g y 0 = 0 := intervalIntegral.integral_same
  have hδ : primitive g y δ ∈ Icc 0 (M * δ) := by
    simpa only [Function.uncurry_apply_pair,h₀,sub_zero] using
      h _ (left_mem_Icc.mpr zero_le_one) δ hd' hd'.1
  have h₁ := mul_le_mul_of_nonneg_left (clip_distance hd hu) (zero_le_one.trans hM)
  rw [he,abs_le]
  rcases le_total u (clip δ u) with hl|hl
  · rw [abs_of_nonneg (sub_nonneg.mpr hl)] at h₁
    have h' := h _ hu _ hv' hl
    simp only [Function.uncurry_apply_pair] at h'
    constructor <;> linarith only [h'.1,h'.2,h₁,hδ.1,hδ.2]
  · rw [abs_of_nonpos (sub_nonpos.mpr hl)] at h₁
    have h' := h _ hv' _ hu hl
    simp only [Function.uncurry_apply_pair] at h'
    constructor <;> linarith only [h'.1,h'.2,h₁,hδ.1,hδ.2]

/-- Theorem 3.32 (nri:tilted:order, before eq:work-recovered).
Sum the endpoint errors over all bands. -/
theorem clipped_error {S : OMinimal} (hd : δ ∈ Ioo (0 : ℝ) (1 / 2)) (hM : 1 ≤ M)
    (hf : ∀ i, Density S V M (f i)) {x : ℝ} (hy : z x ∈ V)
    (hξ : ∀ i, ξ i x ∈ Icc 0 1) :
    |clipped f z ξ δ x - ∑ i, primitive (f i) (z x) (ξ i x)| ≤ 2 * r * M * δ := by
  unfold clipped
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  exact (Finset.sum_le_sum (s := Finset.univ)
    fun i _ ↦ band_error hd hM (hf i) hy (hξ i)).trans_eq (by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]; ring)

#print axioms clip_distance
#print axioms band_error
#print axioms clipped_error

end DefinableGradient.Levels.WorkOrder
