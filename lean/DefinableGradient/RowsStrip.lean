module

public import DefinableGradient.RowsLimit

/-! # Differentiation over the interior of the exceptional set -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.Rows
open OMinimal Formula Minimum

variable {S : OMinimal} {m : ℕ} {k : ℕ+} {U : Set (Point m)}
  {w : Point (m + 1) → Point k}

/-- Lemma 3.10 (lem:rows), apply Lemma 2.53 to the bounded definable
strip map and its actual fiberwise limit. The bound and interval may depend on y. -/
theorem strip_derivative (hm : 0 < m) (ho : IsOpen U) (hu : S.DefSet U)
    (hw : S.DefMap (strip U) w) (hb : Bornology.IsBounded (w '' strip U)) :
    ∃ W ⊆ U, IsOpen W ∧ S.DefSet W ∧ dimension (U \ W) < (m : EReal) ∧
    ∀ y ∈ W, ∃ δ ∈ Ioo (0 : ℝ) 1, ∃ κ : ℝ, 0 < κ ∧ ∀ t ∈ Ioo 0 δ,
      DifferentiableAt ℝ w (concatenate y (singletonCoord t)) ∧
      ‖fderiv ℝ (fun u ↦ w (concatenate u (singletonCoord t))) y‖ ≤ κ := by
  obtain ⟨ω,hω,hl⟩ := strip_limit hm hu hw hb
  have hsub : strip U ⊆ image2 concatenate U (singletonCoord '' Ioi 0) := by
    intro x hx
    refine ⟨_,hx.1,last m 1 x,⟨_,hx.2.1,?_⟩,split_coords x⟩
    ext i
    rw [Fin.fin_one_eq_zero i]
    rfl
  have he (y) (hy : y ∈ U) : Ioo (0 : ℝ) 1 =
      {t ∈ Ioi (0 : ℝ) | concatenate y (singletonCoord t) ∈ strip U} := by
    ext t
    constructor
    · exact fun ht ↦ ⟨ht.1,strip_mem hy ht⟩
    · rintro ⟨_,ht⟩
      have h := ht.2
      rw [last_concat] at h
      exact h
  obtain ⟨W,hs,hwo,hwd,O,_,hoo,_,hsmall,_,hc,hd⟩ :=
    Unary.differentiation_original S m k U ho hu (strip U) hsub (strip_def hm hu)
      w ω hw hω (fun _ ↦ Ioo 0 1) (fun y hy ↦ ⟨Ioo_subset_Ioi_self,he y hy⟩)
      (fun y hy ↦ ⟨by rw [closure_Ioo zero_ne_one]; exact left_mem_Icc.mpr zero_le_one,
        (hl y hy).mono_left (nhdsWithin_mono _ Ioo_subset_Ioi_self)⟩)
  refine ⟨W,hs,hwo,hwd,hsmall,?_⟩
  intro y hy
  obtain ⟨a,ha,hA,ht⟩ := hd y hy
  have hev := (ht.eventually (gt_mem_nhds zero_lt_one)).and (Ioo_mem_nhdsGT ha)
  obtain ⟨b,hb',hB⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hev
  refine ⟨min b (1/2),⟨lt_min hb' (by norm_num),(min_le_right _ _).trans_lt (by norm_num)⟩,
    1 + ‖fderiv ℝ ω y‖,by positivity,?_⟩
  intro t ht'
  obtain ⟨ht₁,ht₂⟩ := hB (show t ∈ Ioo 0 b from ⟨ht'.1,ht'.2.trans_le (min_le_left _ _)⟩)
  refine ⟨(hc.contDiffAt (hoo.mem_nhds (hA _ ht₂))).differentiableAt one_ne_zero,?_⟩
  apply (norm_le_norm_sub_add _ (fderiv ℝ ω y)).trans
  exact add_le_add ((le_add_of_nonneg_right
    (mul_nonneg ht'.1.le (norm_nonneg _))).trans (le_of_lt ht₁)) le_rfl

#print axioms strip_derivative

end DefinableGradient.NormalChart.Rows
