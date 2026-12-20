module

public import DefinableGradient.WorkPrimitiveRows

/-! # The integrated horizontal derivative estimate -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Levels.WorkPrimitive
open Matrix OMinimal Formula Minimum NormalChart

variable {S : OMinimal} {m : ℕ+} {U V : Set (Point m)} {T : Set (Set (Point m))}
  {M : ℝ} {f D : Point m × ℝ → ℝ}

/-- Lemma 3.29 (lem:work-primitive, it:primitive-row), continuity in
the scalar variable of the horizontal derivative in direction b. -/
theorem horizontal_continuous (ho : IsOpen V) (hf : Density S V M f)
    {y} (hy : y ∈ V) (b : Point m) :
    ContinuousOn (fun v ↦ |fderiv ℝ (fun x ↦ f (x,v)) y b|) (Ioo 0 1) := by
  have hop := ho.prod (isOpen_Ioo (a := (0 : ℝ)) (b := 1))
  have hc := (hf.1.continuousOn_fderiv_of_isOpen hop le_rfl).clm_apply
    (continuousOn_const (c := (b, (0 : ℝ))))
  have h : ContinuousOn (fun v ↦ fderiv ℝ f (y,v) (b,0)) (Ioo 0 1) :=
    hc.comp (continuousOn_const.prodMk continuousOn_id) (fun _ hv ↦ ⟨hy,hv⟩)
  apply h.abs.congr
  intro v hv
  have hd := (hf.1.contDiffAt (hop.mem_nhds (show (y,v) ∈ _ from ⟨hy,hv⟩))).differentiableAt
    one_ne_zero
  have hh := hd.hasFDerivAt.comp y ((hasFDerivAt_id y).prodMk (hasFDerivAt_const v y))
  exact congrArg (fun L : Point m →L[ℝ] ℝ ↦ |L b|) hh.fderiv

/-- Lemma 3.29(iv) (lem:work-primitive, eq:kernel-payment).
Integrate the differential row inequality, using the uniform variation
bound for the second summand of the weight. -/
theorem payment (hM : 1 ≤ M) (hT : CompleteOpenFamily S U T) (hv : V ∈ T)
    (ho : IsOpen V) (hf : Density S V M f) :
    ∃ W ∈ T, IsOpen W ∧ W ⊆ V ∧ ∃ (p : ℕ+) (L : ℝ), 1 ≤ L ∧
      ∃ j : Point m → Point p, ContDiffOn ℝ 2 j W ∧ Bornology.IsBounded (j '' W) ∧
        S.DefMap W j ∧ ∀ y ∈ W, ∀ b,
        IntervalIntegrable (fun v ↦ |fderiv ℝ (fun x ↦ f (x,v)) y b|) volume 0 1 ∧
        (∫ v in (0 : ℝ)..1, |fderiv ℝ (fun x ↦ f (x,v)) y b|) ≤
          L * ‖fderiv ℝ j y b‖ := by
  obtain ⟨N,hN⟩ := variation hM ho hf
  obtain ⟨W,hW,hw,hs,p,j,hj,hb,hd,hr⟩ := rows hT hv ho hf
  have hm : (1 : ℝ) ≤ m.val := by exact_mod_cast m.pos
  have hM' := zero_le_one.trans hM
  refine ⟨W,hW,hw,hs,p,4 * m.val * (1 + N.val * M),?_,j,hj,hb,hd,?_⟩
  · exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) hm)
      (le_add_of_nonneg_right (by positivity))
  intro y hy b
  let K := ‖fderiv ℝ j y b‖
  let g := fun v ↦ |deriv (fun t ↦ f (y,t)) v|
  let F := fun v ↦ |fderiv ℝ (fun x ↦ f (x,v)) y b|
  let H := fun v ↦ 4 * m.val * (1 + g v) * K
  obtain ⟨hi,hg⟩ := hN y (hs hy)
  have h1 : IntervalIntegrable (fun _ ↦ (1 : ℝ)) volume 0 1 := intervalIntegrable_const
  have hH : IntervalIntegrable H volume 0 1 :=
    ((h1.add hi).const_mul (4 * m.val)).mul_const _
  have hle (v) (h : v ∈ Ioo (0 : ℝ) 1) : F v ≤ H v := hr y hy v h b
  have hF : IntervalIntegrable F volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at hH ⊢
    refine hH.mono' ((horizontal_continuous ho hf (hs hy) b).aestronglyMeasurable
      measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv'
    rw [Real.norm_of_nonneg (show 0 ≤ F v from abs_nonneg _)]
    exact hle v hv'
  refine ⟨hF,(intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one hF hH hle).trans ?_⟩
  unfold H g
  rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add h1 hi,intervalIntegral.integral_const,smul_eq_mul,
    sub_zero,one_mul]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add_right hg 1) (by positivity)) (norm_nonneg _)

#print axioms horizontal_continuous
#print axioms payment

end DefinableGradient.Levels.WorkPrimitive
