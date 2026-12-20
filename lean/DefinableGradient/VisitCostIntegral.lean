module

public import DefinableGradient.VisitCostPieces
public import DefinableGradient.ClusterLength

/-! # The scalar integral on each convex piece -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Visits.Cost
open Matrix OMinimal Formula Minimum Time NormalChart Blocks ScalarCounts

variable {p : ℕ+} {τ s t : ℝ} {O Z : Set ℝ}
  {j : ℝ → Point p} {α : Point p} {l : ℕ+}
open intervalIntegral

set_option maxHeartbeats 450000 in
-- Coordinate evaluation, the endpoint closure and the scalar FTC share the same derivative.
/-- Lemma 3.37 (nri:debit, eq:s3-sign-integral). Convex pieces need
not contain either endpoint. Pass the weak sign identity to the closure
by continuity, and integrate between the infimum and the supremum. -/
theorem sign_integral (ho : IsOpen O) (hj : ContDiffOn ℝ 1 j O) (hi : Icc s t ⊆ O)
    (hτ : ∀ b ∈ Icc s t, ‖j b - α‖ ≤ τ) (hz : Z ⊆ Icc s t)
    (hne : Z.Nonempty) (hc : Convex ℝ Z) (i : Fin p)
    (hs : ∃ a : SignValue, ∀ b ∈ Z, Real.sign (deriv j b i) = a.val) :
    (∫ b in sInf Z..sSup Z, |deriv j b i|) = |j (sSup Z) i - j (sInf Z) i| ∧
      |j (sSup Z) i - j (sInf Z) i| ≤ 2 * τ := by
  have h₀ := bddBelow_Icc.mono hz
  have h₁ := bddAbove_Icc.mono hz
  have hl := csInf_mem_closure hne h₀
  have hh := csSup_mem_closure hne h₁
  have hd := closure_minimal hz isClosed_Icc
  have hsub := hd.trans hi
  have hu := hc.closure.ordConnected.uIcc_subset hl hh
  have hle := csInf_le_csSup hne h₀ h₁
  have hcont : ContinuousOn (fun b ↦ deriv j b i) (closure Z) :=
    ((PiLp.continuous_apply 2 (fun _ : Fin p ↦ ℝ) i).comp_continuousOn
      (hj.continuousOn_deriv_of_isOpen ho le_rfl)).mono hsub
  obtain ⟨a,ha⟩ := hs
  have he (b) (hb : b ∈ Z) : a.val * deriv j b i = |deriv j b i| := by
    rw [← ha _ hb]
    rcases lt_trichotomy (deriv j b i) 0 with h|h|h
    · rw [Real.sign_of_neg h,neg_one_mul,abs_of_neg h]
    · rw [h,mul_zero,abs_zero]
    · rw [Real.sign_of_pos h,one_mul,abs_of_pos h]
  obtain ⟨e,he₁,heq⟩ := Cluster.choose_orientation (f := fun b ↦ deriv j b i) he
  have hcl : EqOn (fun b ↦ e * deriv j b i) (fun b ↦ |deriv j b i|) (closure Z) :=
    Set.EqOn.of_subset_closure (s := Z) (fun _ hb ↦ heq _ hb)
      (continuousOn_const.mul hcont) hcont.abs subset_closure Subset.rfl
  have hder (b) (hb : b ∈ uIcc (sInf Z) (sSup Z)) :
      HasDerivAt (fun x ↦ e * j x i) |deriv j b i| b := by
    have ha' : e * deriv j b i = |deriv j b i| := hcl (hu hb)
    rw [← ha']
    exact (Cluster.coord_derivative
      ((hj.contDiffAt (ho.mem_nhds (hsub (hu hb)))).differentiableAt one_ne_zero) i).const_mul e
  constructor
  · have hp := intervalIntegral.integral_nonneg (μ := volume) hle
      (f := fun b ↦ |deriv j b i|) (fun _ _ ↦ abs_nonneg _)
    have hft := integral_eq_sub_of_hasDerivAt hder (hcont.abs.mono hu).intervalIntegrable
    rw [← abs_of_nonneg hp,hft,← mul_sub,abs_mul,he₁,one_mul]
  · calc
      _ = ‖(j (sSup Z) - j (sInf Z)) i‖ := by rw [Real.norm_eq_abs,PiLp.sub_apply]
      _ ≤ ‖j (sSup Z) - j (sInf Z)‖ := PiLp.norm_apply_le _ _
      _ ≤ ‖j (sSup Z) - α‖ + ‖j (sInf Z) - α‖ := by
        simpa only [dist_eq_norm] using dist_triangle_right (j (sSup Z)) (j (sInf Z)) α
      _ ≤ _ := by linarith [hτ _ (hd hl),hτ _ (hd hh)]

#print axioms sign_integral

end DefinableGradient.Visits.Cost
