module

public import DefinableGradient.NoReturnField

/-! # The compact fiber maximum -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Barrier.NoReturn
open NormalChart OMinimal Formula Minimum

variable (C : Normal)

/-- Lemma 2.59 (nri:s2:noreturn, nri:s2:fiber-bound), the quantity optimized on each fiber. -/
def size (z : Point (dim C.m C.k)) := ‖field C z‖ + ‖derMatrix C z‖

abbrev unitFiber := ↥(Metric.closedBall (0 : Point C.k) 1)
def sample (b : Point C.m) (v : unitFiber C) :=
  size C (concatenate b (radius C b • v.val))
def fiberMax (b : Point C.m) := sSup (sample C b '' univ)
def speed (b : Point C.m) := 1 + fiberMax C b

/-- Lemma 2.59 (nri:s2:noreturn, nri:s2:fiber-bound). The compact parameter set samples the
whole closed fiber, including its boundary. -/
theorem sample_mem (b) (hb : b ∈ base C) (v : unitFiber C) :
    ‖radius C b • v.val‖ ≤ radius C b := by
  have hr := (radius_positive C).2.2 b hb
  have hv : ‖v.val‖ ≤ 1 := by simpa only [Metric.mem_closedBall,dist_zero_right] using v.property
  rw [norm_smul,Real.norm_of_nonneg hr.le]
  exact mul_le_of_le_one_right hr.le hv

/-- Lemma 2.59 (nri:s2:noreturn, nri:s2:fiber-bound), joint continuity on O times the unit ball. -/
theorem sample_cont :
    Continuous (fun p : ↥(base C) × unitFiber C ↦ sample C p.1.val p.2) := by
  have hc : ContinuousOn (size C) (disk C) :=
    (field_data C).1.norm.add (matrix_data C).1.norm
  have hb : Continuous (fun p : ↥(base C) × unitFiber C ↦ p.1.val) :=
    continuous_subtypeVal.comp continuous_fst
  have hr := (radius_positive C).2.1.comp_continuous hb (fun p ↦ p.1.property)
  have hv : Continuous (fun p : ↥(base C) × unitFiber C ↦ p.2.val) :=
    continuous_subtypeVal.comp continuous_snd
  exact hc.comp_continuous ((unpack C.m C.k.val).symm.continuous.comp
    (hb.prodMk (hr.smul hv))) (fun p ↦
      (radius_ball C _ p.1.property _ (sample_mem C _ p.1.property _)).1)

/-- Lemma 2.59 (nri:s2:noreturn, nri:s2:fiber-bound), Berge's theorem in the fixed compact
parameter case. No extension of the field outside the disk is used. -/
theorem max_cont : ContinuousOn (fiberMax C) (base C) := by
  let : CompactSpace (unitFiber C) := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  apply continuousOn_iff_continuous_domRestrict.mpr
  exact isCompact_univ.continuous_sSup (f := fun b : ↥(base C) ↦ sample C b.val) (sample_cont C)

set_option maxHeartbeats 800000 in
-- Compact subtypes and rescaling are expressed in several equivalent topologies.
/-- Lemma 2.59 (nri:s2:noreturn, nri:s2:fiber-bound), the extreme value theorem and rescaling
of the closed unit ball. -/
theorem max_attained (b) (hb : b ∈ base C) :
    (∃ v : unitFiber C, fiberMax C b = sample C b v) ∧
    ∀ y : Point C.k, ‖y‖ ≤ radius C b → size C (concatenate b y) ≤ fiberMax C b := by
  have hi : Continuous (fun v : unitFiber C ↦ ((⟨b,hb⟩ : ↥(base C)),v)) :=
    continuous_const.prodMk continuous_id
  have hc := (sample_cont C).comp hi
  change Continuous (sample C b) at hc
  let : CompactSpace (unitFiber C) := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let v₀ : unitFiber C := ⟨0,Metric.mem_closedBall_self zero_le_one⟩
  obtain ⟨v,_,he,hl⟩ := isCompact_univ.exists_sSup_image_eq_and_ge
    ⟨v₀,mem_univ _⟩ hc.continuousOn
  refine ⟨⟨v,he⟩,fun y hy ↦ ?_⟩
  have hr := (radius_positive C).2.2 b hb
  have hp : (radius C b)⁻¹ • y ∈ Metric.closedBall (0 : Point C.k) 1 := by
    rw [Metric.mem_closedBall,dist_zero_right,norm_smul,norm_inv,Real.norm_of_nonneg hr.le,
      inv_mul_le_iff₀ hr,mul_one]
    exact hy
  have h := (hl ⟨_,hp⟩ (mem_univ _)).trans_eq he.symm
  simp only [sample,smul_inv_smul₀ hr.ne'] at h
  exact h

#print axioms size
#print axioms sample
#print axioms fiberMax
#print axioms speed
#print axioms sample_mem
#print axioms sample_cont
#print axioms max_cont
#print axioms max_attained

end DefinableGradient.Barrier.NoReturn
