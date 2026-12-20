module

public import DefinableGradient.NoReturnCurve
public import DefinableGradient.ClusterDifferential

/-! # Energy dissipation between two physical zeros -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Barrier.NoReturn
open NormalChart OMinimal Formula Minimum

open MeasureTheory Matrix
variable (C : Normal)

def outside := interior (C.U \ base C)
def loss (t : ℝ) := ⟪deriv C.x t,toEuclideanLin (C.M (C.x t)) (deriv C.x t)⟫

/-- Lemma 2.59 (nri:s2:noreturn, nri:s2:point), a zero normal over Z is a physical zero. -/
theorem at_origin {u} (hu : u ∈ C.𝓙 ∩ C.B ⁻¹' outside C) (hn : C.n u = 0) :
    C.x u = C.P (C.B u) ∧ C.x u = 0 := by
  have h := (chart_path C hu.1).symm
  rw [hn,chartMap,Function.comp_apply,unpack_cat,C.expression _
    (by simpa only [hn] using (C.coords _ hu.1).1),map_zero,add_zero] at h
  have hb : C.B u ∈ C.U \ base C := interior_subset hu.2
  refine ⟨h,?_⟩
  by_contra hne
  apply hb.2
  refine ⟨hb.1,?_⟩
  change C.P (C.B u) ∈ C.Ω \ {0}
  rw [← h]
  exact ⟨C.flow.range (C.time.domain C.visits.1 hu.1),hne⟩

/-- Lemma 2.59 (nri:s2:noreturn, nri:s2:point), continuity of the metric quadratic form. -/
theorem loss_cont : ContinuousOn (loss C) C.J := by
  have hv := C.flow.path.continuousOn_deriv_of_isOpen C.flow.interval.2.1 le_rfl
  have hm := C.flow.continuousM.comp C.flow.path.continuousOn
    (fun _ ht ↦ C.flow.domain (C.flow.range ht))
  exact hv.inner ((chartAction.continuous.comp_continuousOn hm).clm_apply hv)

/-- Lemma 2.59 (nri:s2:noreturn, nri:s2:point), the chain rule for the negative potential. -/
theorem loss_derivative {u} (hu : u ∈ C.J) :
    HasDerivAt (fun t ↦ -C.F (C.x t)) (loss C u) u := by
  have hz := C.flow.range hu
  have hv := C.flow.flow u hu
  have hf := (C.flow.regular.contDiffAt
    (C.flow.openDomain.mem_nhds hz)).differentiableAt one_ne_zero
  have he := (field_equation (F := C.F) _ _ (C.flow.metric _ (C.flow.domain hz)).2).mpr
    (C.flow.field _ hz)
  have h : HasDerivAt (C.F ∘ C.x) ⟪gradient C.F (C.x u),C.X (C.x u)⟫ u :=
    hf.hasGradientAt.hasFDerivAt.comp_hasDerivAt u hv
  rw [← he,inner_neg_left,real_inner_comm] at h
  rw [loss,hv.deriv]
  simpa only [neg_neg] using! h.neg

/-- Lemma 2.59 (nri:s2:noreturn, nri:s2:point), the two equalities of the energy integral. -/
theorem point {s t} (hs : s ∈ C.𝓙 ∩ C.B ⁻¹' outside C)
    (ht : t ∈ C.𝓙 ∩ C.B ⁻¹' outside C) (hst : s < t) (hns : C.n s = 0) (hnt : C.n t = 0) :
    (∫ u in s..t, loss C u) = C.F (C.x s) - C.F (C.x t) ∧ C.F (C.x s) - C.F (C.x t) = 0 := by
  have hj := C.time.domain C.visits.1
  have hi : uIcc s t ⊆ C.J := by
    rw [uIcc_of_le hst.le]
    exact C.flow.interval.2.2.out (hj hs.1) (hj ht.1)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun _ hu ↦ loss_derivative C (hi hu))
    ((loss_cont C).mono hi).intervalIntegrable
  exact ⟨he.trans (by ring),by rw [(at_origin C hs hns).2,(at_origin C ht hnt).2,sub_self]⟩

/-- Lemma 2.59 (nri:s2:noreturn, nri:s2:point), a nonzero velocity in the interior would
give strictly positive integral by continuity and positive definiteness. -/
theorem stationary {s t u} (hs : s ∈ C.𝓙 ∩ C.B ⁻¹' outside C)
    (ht : t ∈ C.𝓙 ∩ C.B ⁻¹' outside C) (hns : C.n s = 0) (hnt : C.n t = 0)
    (hu : u ∈ Ioo s t) : deriv C.x u = 0 := by
  have hst := hu.1.trans hu.2
  have hj := C.time.domain C.visits.1
  have hi := C.flow.interval.2.2.out (hj hs.1) (hj ht.1)
  have hpos (v) (hv : v ∈ Icc s t) (hne : deriv C.x v ≠ 0) : 0 < loss C v :=
    Cluster.quadratic_pos (C.flow.metric _ (C.flow.domain (C.flow.range (hi hv)))).2 hne
  have hn : 0 ≤ᵐ[volume.restrict (uIoc s t)] loss C := by
    rw [EventuallyLE,uIoc_of_le hst.le,ae_restrict_iff' measurableSet_Ioc]
    filter_upwards with v hv
    by_cases h : deriv C.x v = 0
    · change 0 ≤ loss C v
      rw [loss,h,inner_zero_left]
    exact (hpos _ (Ioc_subset_Icc_self hv) h).le
  by_contra hne
  have hp := hpos _ (Ioo_subset_Icc_self hu) hne
  have hc := (loss_cont C).continuousAt
    (C.flow.interval.2.1.mem_nhds (hi (Ioo_subset_Icc_self hu)))
  have hm : Function.support (loss C) ∩ Ioc s t ∈ 𝓝 u :=
    inter_mem (hc.eventually_ne hp.ne') (Ioc_mem_nhds hu.1 hu.2)
  have h := (intervalIntegral.integral_pos_iff_support_of_nonneg_ae' hn
    (((loss_cont C).mono hi).intervalIntegrable_of_Icc hst.le)).mpr
      ⟨hst,Measure.measure_pos_of_mem_nhds _ hm⟩
  obtain ⟨he,hz⟩ := point C hs ht hst hns hnt
  exact h.ne' (he.trans hz)

#print axioms outside
#print axioms loss
#print axioms at_origin
#print axioms loss_cont
#print axioms loss_derivative
#print axioms point
#print axioms stationary

end DefinableGradient.Barrier.NoReturn
