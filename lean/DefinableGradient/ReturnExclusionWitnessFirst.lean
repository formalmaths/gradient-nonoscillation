module

public import DefinableGradient.ReturnExclusionWitnessArea

/-! # First contacts in the two legs -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Exclusion
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions
open Return

variable {k : ℕ} {u : ℝ → ℝ} {ω : ℝ → Point k} {s t v ε : ℝ}

/-- Proposition 6.8 (prop:return, eq:return-contacts). The first
contact on either leg is attained by compactness. The intermediate
value theorem forces the signed function to be negative before
that contact, so its left slopes are nonnegative. -/
theorem first_contact (hst : s < t) (hc : ContinuousOn u (Icc s t))
    (hd : ∀ r ∈ Icc s t, DifferentiableAt ℝ u r)
    (hs : ε * (u s - v) < 0) (ht : 0 < ε * (u t - v))
    (hv : v ∉ u '' discard u ω (Icc s t)) :
    ∃ c ∈ Ioo s t, IsLeast (Icc s t ∩ u ⁻¹' {v}) c ∧
      u c = v ∧ 0 < ε * deriv u c ∧ ‖deriv ω c‖ ≤ |deriv u c| := by
  let w := fun x ↦ ε * (u x - v)
  have hε : ε ≠ 0 := left_ne_zero_of_mul hs.ne
  have he (x) : w x = 0 ↔ u x = v :=
    (mul_eq_zero.trans (or_iff_right hε)).trans sub_eq_zero
  have hw : ContinuousOn w (Icc s t) := continuousOn_const.mul (hc.sub continuousOn_const)
  obtain ⟨x,hx,h₀⟩ := intermediate_value_Icc hst.le hw
    (show (0 : ℝ) ∈ Icc _ _ from ⟨hs.le,ht.le⟩)
  obtain ⟨c,hmin⟩ := (compact_zero_set isCompact_Icc hw).exists_isLeast ⟨x,hx,h₀⟩
  have hzc : w c = 0 := hmin.1.2
  have hac : s < c := hmin.1.1.1.lt_of_ne fun h ↦ hs.ne (h.symm ▸ hzc)
  have hcb : c < t := hmin.1.1.2.lt_of_ne fun h ↦ ht.ne' (h ▸ hzc)
  have huc := (he c).mp hzc
  have haway : ¬ (deriv u c = 0 ∨ |deriv u c| < ‖deriv ω c‖) :=
    fun h ↦ hv ⟨c,⟨hmin.1.1,h⟩,huc⟩
  have hneg (r : ℝ) (hr : r ∈ Ico s c) : w r < 0 := by
    by_contra! h
    have hsub := Icc_subset_Icc (le_refl s) (hr.2.trans hcb).le
    obtain ⟨x,hx,h₀⟩ := intermediate_value_Icc hr.1 (hw.mono hsub)
      (show (0 : ℝ) ∈ Icc _ _ from ⟨hs.le,h⟩)
    exact hr.2.not_ge ((hmin.2 ⟨hsub hx,h₀⟩).trans hx.2)
  have hdw : HasDerivAt w (ε * deriv u c) c :=
    ((hd c hmin.1.1).hasDerivAt.sub_const v).const_mul ε
  have hn : 0 ≤ ε * deriv u c := by
    apply ge_of_tendsto (hdw.tendsto_slope.mono_left (nhdsLT_le_nhdsNE c))
    filter_upwards [Ico_mem_nhdsLT hac] with r hr
    rw [slope_comm,slope_def_field,hzc]
    exact div_nonneg (sub_nonneg.mpr (hneg r hr).le) (sub_nonneg.mpr hr.2.le)
  refine ⟨c,⟨hac,hcb⟩,⟨⟨hmin.1.1,huc⟩,?_⟩,huc,
    hn.lt_of_ne (mul_ne_zero hε (fun h ↦ haway (.inl h))).symm,
    le_of_not_gt (fun h ↦ haway (.inr h))⟩
  exact fun r hr ↦ hmin.2 ⟨hr.1,(he r).mpr hr.2⟩

#print axioms first_contact


end DefinableGradient.Polar.Exclusion
