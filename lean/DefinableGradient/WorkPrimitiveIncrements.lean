module

public import DefinableGradient.WorkSquareOriginal
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Integrability and monotonicity of the primitive -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Levels.WorkPrimitive
open Matrix OMinimal Formula Minimum NormalChart

variable {S : OMinimal} {m : ℕ} {V : Set (Point m)} {M : ℝ}
  {f D : Point m × ℝ → ℝ}

/-- Lemma 3.29 (lem:work-primitive, it:primitive-increments), integrability
on the whole interval from the bound on its open interior. -/
theorem integrable (hf : Density S V M f) {y} (hy : y ∈ V) :
    IntegrableOn (fun v ↦ f (y,v)) (Ioo 0 1) volume := by
  have hc : ContinuousOn (fun v ↦ f (y,v)) (Ioo 0 1) :=
    hf.1.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
      (fun _ hv ↦ ⟨hy,hv⟩)
  have hi : IntegrableOn (fun _ ↦ M) (Ioo (0 : ℝ) 1) volume :=
    integrableOn_const (by simp)
  refine hi.mono' (hc.aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
  have h := hf.2.1 (show (y,v) ∈ V ×ˢ Ioo 0 1 from ⟨hy,hv⟩)
  rw [Real.norm_of_nonneg h.1.le]
  exact h.2

/-- Lemma 3.29(ii) (lem:work-primitive, it:primitive-increments),
additivity followed by comparison with 0 and M on the open subinterval. -/
theorem increments (hf : Density S V M f)
    (hD : ∀ y ∈ V, ∀ t ∈ Icc 0 1, D (y, t) = primitive f y t)
    (y) (hy : y ∈ V) (s) (hs : s ∈ Icc (0 : ℝ) 1)
    (t) (ht : t ∈ Icc (0 : ℝ) 1) (hst : s ≤ t) :
    D (y, t) - D (y, s) ∈ Icc 0 (M * (t - s)) := by
  let g := fun v ↦ f (y,v)
  have hi (a b : ℝ) (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a ≤ b) :
      IntervalIntegrable g volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mpr
      ((integrable hf hy).mono_set (Ioo_subset_Ioo ha hb))
  have h := hi s t hs.1 ht.2 hst
  have he : D (y,t) - D (y,s) = ∫ v in s..t, g v := by
    rw [hD y hy _ ht,hD y hy _ hs,sub_eq_iff_eq_add,add_comm]
    exact (intervalIntegral.integral_add_adjacent_intervals (hi 0 s le_rfl hs.2 hs.1) h).symm
  have hval (v) (hv : v ∈ Ioo s t) : g v ∈ Ioc 0 M :=
    hf.2.1 (show (y,v) ∈ V ×ˢ Ioo 0 1 from ⟨hy,Ioo_subset_Ioo hs.1 ht.2 hv⟩)
  rw [he]
  constructor
  · have hl := intervalIntegral.integral_mono_on_of_le_Ioo hst
      (intervalIntegrable_const (c := (0 : ℝ))) h (fun x hx ↦ (hval x hx).1.le)
    simpa using hl
  · have hu := intervalIntegral.integral_mono_on_of_le_Ioo hst h
      (intervalIntegrable_const (c := M)) (fun x hx ↦ (hval x hx).2)
    simpa only [intervalIntegral.integral_const,smul_eq_mul,mul_comm M] using hu

#print axioms integrable
#print axioms increments

end DefinableGradient.Levels.WorkPrimitive
