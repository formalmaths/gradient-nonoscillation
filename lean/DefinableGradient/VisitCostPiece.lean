module

public import DefinableGradient.VisitCostIntegral

/-! # The speed bound on a convex time piece -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Visits.Cost
open Matrix OMinimal Formula Minimum Time NormalChart Blocks ScalarCounts

variable {p : ℕ+} {τ s t : ℝ} {O Z : Set ℝ}
  {j : ℝ → Point p} {α : Point p} {l : ℕ+}
open intervalIntegral

/-- Lemma 3.37 (nri:debit, eq:s3-sign-integral, eq:s3-local-cost).
Sum the p coordinate bounds and use the nonnegative integral on
the closed interval to bound the integral on the piece itself. -/
theorem piece_cost (ho : IsOpen O) (hj : ContDiffOn ℝ 1 j O) (hi : Icc s t ⊆ O)
    (hτ : ∀ b ∈ Icc s t, ‖j b - α‖ ≤ τ) (hz : Z ⊆ Icc s t)
    (hne : Z.Nonempty) (hc : Convex ℝ Z)
    (hs : ∀ i : Fin p, ∃ a : SignValue, ∀ b ∈ Z, Real.sign (deriv j b i) = a.val) :
    (∫ b in Z, ‖deriv j b‖) ≤ 2 * p.val * τ := by
  let g : Fin p → ℝ → ℝ := fun i b ↦ |deriv j b i|
  have h₀ := bddBelow_Icc.mono hz
  have h₁ := bddAbove_Icc.mono hz
  have hle := csInf_le_csSup hne h₀ h₁
  have hzt : Icc (sInf Z) (sSup Z) ⊆ Icc s t :=
    Icc_subset_Icc (le_csInf hne (fun _ hx ↦ (hz hx).1)) (csSup_le hne (fun _ hx ↦ (hz hx).2))
  have hzc : Z ⊆ Icc (sInf Z) (sSup Z) :=
    fun _ hx ↦ ⟨csInf_le h₀ hx,le_csSup h₁ hx⟩
  have hcont := (hj.continuousOn_deriv_of_isOpen ho le_rfl).mono (hzt.trans hi)
  have hg (i : Fin p) (_ : i ∈ Finset.univ) :
      Integrable (g i) (volume.restrict (Icc (sInf Z) (sSup Z))) :=
    ((PiLp.continuous_apply 2 (fun _ : Fin p ↦ ℝ) i).comp_continuousOn hcont).abs.integrableOn_Icc
  have hsum := integrable_finsetSum Finset.univ hg
  have hn : IntegrableOn (fun b ↦ ‖deriv j b‖) (Icc (sInf Z) (sSup Z)) :=
    hcont.norm.integrableOn_Icc
  calc
    _ ≤ ∫ b in Icc (sInf Z) (sSup Z), ‖deriv j b‖ :=
      setIntegral_mono_set hn (ae_of_all _ fun _ ↦ norm_nonneg _) (ae_of_all _ fun _ h ↦ hzc h)
    _ ≤ ∫ b in Icc (sInf Z) (sSup Z), ∑ i, g i b :=
      setIntegral_mono_on hn hsum measurableSet_Icc (fun _ _ ↦ Cluster.norm_le_abs_sum _)
    _ = ∑ i, ∫ b in Icc (sInf Z) (sSup Z), g i b := MeasureTheory.integral_finsetSum _ hg
    _ ≤ ∑ _i : Fin p, 2 * τ := by
      apply Finset.sum_le_sum
      intro i _
      rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hle]
      have hh := sign_integral ho hj hi hτ hz hne hc i (hs i)
      exact hh.1.trans_le hh.2
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]; ring

#print axioms piece_cost

end DefinableGradient.Visits.Cost
