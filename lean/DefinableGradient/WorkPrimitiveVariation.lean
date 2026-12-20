module

public import DefinableGradient.WorkPrimitiveSum

/-! # Uniform variation of the density on the open energy interval -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Levels.WorkPrimitive
open Matrix OMinimal Formula Minimum NormalChart

variable {S : OMinimal} {m : ℕ} {V : Set (Point m)} {M : ℝ}
  {f D : Point m × ℝ → ℝ}

/-- Lemma 3.29 (lem:work-primitive, eq:kernel-variation), sum the
bounds on the moving intervals. The derivative is zero off their union. -/
theorem variation (hM : 1 ≤ M) (ho : IsOpen V) (hf : Density S V M f) :
    ∃ N : ℕ+, ∀ y ∈ V, IntervalIntegrable
      (fun v ↦ |deriv (fun t ↦ f (y,t)) v|) volume 0 1 ∧
      (∫ v in (0 : ℝ)..1, |deriv (fun t ↦ f (y,t)) v|) ≤ N.val * M := by
  obtain ⟨N,hN⟩ := components_uniform (moving_family ho hf)
  refine ⟨N,fun y hy ↦ ?_⟩
  let g := fun v ↦ f (y,v)
  let A := {v ∈ Ioo 0 1 | deriv g v ≠ 0}
  let F := fun v ↦ |deriv g v|
  have hc : ContDiffOn ℝ 1 g (Ioo 0 1) :=
    hf.1.comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ h ↦ ⟨hy,h⟩)
  have hm : MapsTo g (Ioo 0 1) (Ioc 0 M) := fun _ h ↦ hf.2.1 ⟨hy,h⟩
  have ha : IsOpen A := by
    apply isOpen_iff_mem_nhds.mpr
    intro v hv
    have hd := (hc.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl).continuousAt
      (isOpen_Ioo.mem_nhds hv.1)
    exact inter_mem (isOpen_Ioo.mem_nhds hv.1) (hd.eventually_ne hv.2)
  have hcy := hN y
  simp only [mem_prod,hy,true_and] at hcy
  obtain ⟨hi,hb⟩ := sum_components (F := F) (zero_le_one.trans hM) ha hcy.1 hcy.2
    (fun _ hj ↦ interval_variation hc hm ha hj)
  have he : EqOn F (A.indicator F) (Ioo 0 1) := by
    intro v hv
    by_cases h : deriv g v = 0
    · rw [indicator_of_notMem (show v ∉ A from fun hh ↦ hh.2 h)]
      exact (congrArg abs h).trans abs_zero
    · exact (indicator_of_mem (show v ∈ A from ⟨hv,h⟩) F).symm
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one,
    intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo]
  rw [integrableOn_congr_fun he measurableSet_Ioo,setIntegral_congr_fun measurableSet_Ioo he]
  refine ⟨((integrable_indicator_iff ha.measurableSet).mpr hi).integrableOn,?_⟩
  rw [integral_indicator ha.measurableSet,Measure.restrict_restrict ha.measurableSet,
    inter_eq_self_of_subset_left (show A ⊆ Ioo 0 1 from fun _ h ↦ h.1)]
  exact hb

#print axioms variation

end DefinableGradient.Levels.WorkPrimitive
