module

public import DefinableGradient.ClockCases
public import DefinableGradient.ClockEnergyFlow
public import DefinableGradient.ClockIntegral
public import DefinableGradient.Rotation

/-! # Orienting the unit clock and deciding the critical set -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator MatrixOrder RealInnerProductSpace
namespace DefinableGradient.Observations.Tangent
open Time Formula Minimum OMinimal

open Blocks Matrix

/-- Corollary 8.7 (nri:unit-tangent). Pass strictly beyond two
cutoffs using the maximum in the open interval. -/
theorem later {J : Set ℝ} (ho : IsOpen J) {a b : ℝ} (ha : a ∈ J) (hb : b ∈ J) :
    ∃ c ∈ J, a < c ∧ b < c := by
  have hm : max a b ∈ J := by rcases max_choice a b with h|h <;> rwa [h]
  obtain ⟨c,hc,h⟩ := Clock.later ho hm
  exact ⟨c,hc,max_lt_iff.mp h⟩

#print axioms later

variable (C : Clock) {z : ℝ}
local notation "O" => oriented C.I z
local notation "x" => turn C.θ z
local notation "D" => chartD C.U (C.p z) (C.v z) (C.ε z)
local notation "w" => (fun r ↦ unitMap (z • C.X (x r)))

/-- Corollary 8.7 (nri:unit-tangent). Openness of zJ. -/
theorem open_end (hz : z ∈ C.Z) : IsOpen O := by
  rw [C.oriented_eq hz]
  exact isOpen_interior.preimage (continuous_const.mul continuous_id)

#print axioms open_end

/-- Corollary 8.7 (nri:unit-tangent), eq:obs-clock. For the unit
clock integrate the almost-everywhere oriented flow, then differentiate
the primitive of its continuous right hand side. -/
theorem unit_flow (h : C.rate '' interior C.I = {1}) (hz : z ∈ C.Z) :
    ContDiffOn ℝ 1 x O ∧ ∀ r ∈ O, HasDerivAt x (z • C.X (x r)) r := by
  have ho := open_end C hz
  have hc := convex_iff_ordConnected.mp (C.oriented_convex hz)
  have ha := C.turn_ac hz
  let V := fun r ↦ z • C.X (x r)
  have hv : ContinuousOn V O := (continuousOn_const (c := z)).smul
    (C.fields.1.comp (Clock.path_continuous ho ha) (C.turn_maps hz))
  have hi {s t : ℝ} (hs : s ∈ O) (ht : t ∈ O) (hst : s ≤ t) :
      x t - x s = ∫ r in s..t, V r := by
    refine (Clock.ac_increment (V := V) hst (ha _ hs _ ht hst) ?_).2.symm
    filter_upwards [(C.turn_flow hz).2] with r hr h'
    have hr' := hc.out hs ht h'
    have hm := hr hr'
    have hz' : z * r ∈ interior C.I := by rw [C.oriented_eq hz] at hr'; exact hr'
    have he : C.rate (z * r) = 1 :=
      show C.rate (z * r) ∈ ({1} : Set ℝ) from h ▸ mem_image_of_mem C.rate hz'
    rwa [he,one_mul] at hm
  have hd (r) (hr : r ∈ O) : HasDerivAt x (V r) r := by
    have h' := intervalIntegral.integral_hasDerivAt_right
      (hv.mono (hc.uIcc_subset hr hr)).intervalIntegrable
      (hv.stronglyMeasurableAtFilter ho r hr) (hv.continuousAt (ho.mem_nhds hr))
    apply (h'.add_const (x r)).congr_of_eventuallyEq
    filter_upwards [ho.mem_nhds hr] with s hs
    apply sub_eq_iff_eq_add.mp
    rcases le_total r s with hl|hl
    · exact hi hr hs hl
    rw [intervalIntegral.integral_symm]
    exact (neg_sub _ _).symm.trans (congrArg Neg.neg (hi hs hr hl))
  refine ⟨(contDiffOn_one_iff_derivWithin ho.uniqueDiffOn).mpr
    ⟨fun r hr ↦ (hd r hr).differentiableAt.differentiableWithinAt, ?_⟩, hd⟩
  exact hv.congr fun r hr ↦ (hd r hr).hasDerivWithinAt.derivWithin (ho.uniqueDiffOn _ hr)

#print axioms unit_flow

/-- Corollary 8.7 (nri:unit-tangent), eq:obs-fields. Apply the
incidence clause of Corollary 8.2 to the definable critical set of F.
The invertible metric identifies this set with the zeros of velocity. -/
theorem decide_velocity (hc : ClocksStatement) (hz : z ∈ C.Z)
    (hd : ∀ r ∈ O, HasDerivAt x (z • C.X (x r)) r) :
    ∃ c ∈ O, deriv x '' (O ∩ Ioi c) = {0} ∨ 0 ∉ deriv x '' (O ∩ Ioi c) := by
  let E := {y ∈ C.U | gradient C.F y = 0}
  have hE : C.S.DefSet E := by
    have hg := gradient_def C.S C.hU.1 C.hF.1 C.hF.2
    have hid : Tuple (id : Point C.n → Point C.n) := fun i ↦ Formula.coord i
    have h0 : Tuple (fun _ : Point C.n ↦ (0 : Point C.n)) := fun _ ↦ Formula.const 0
    apply iff_test (graph hg C.n.pos C.n.pos hid h0)
    exact fun y ↦ and_congr_right fun _ ↦ eq_comm
  have he (r) (hr : r ∈ O) : x r ∈ E ↔ deriv x r = 0 := by
    have hu := C.turn_maps hz hr
    have hz0 : z ≠ 0 := by rcases C.hZ.2 z hz with rfl|rfl <;> norm_num
    rw [(hd _ hr).deriv,smul_eq_zero,or_iff_right hz0,
      (C.fields.2.2 _ hu).1,neg_eq_zero,metricGradient]
    change (_ ∧ _) ↔ _
    rw [and_iff_right hu]
    constructor
    · intro hg
      rw [hg,map_zero]
    intro hv
    have hM := (C.hM.2 _ hu).2
    rw [← Rotation.act_one (gradient C.F (x r)),
      ← Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hM.det_pos.ne'),
      Rotation.act_mul,hv,map_zero]
  obtain ⟨c,hc,e,he',hi⟩ := (hc C z hz).2.1 E (fun _ hy ↦ hy.1) hE
  refine ⟨c,hc,?_⟩
  rcases he' with rfl|rfl
  · right
    rintro ⟨r,hr,hzero⟩
    have h := hi r hr
    rw [hit,indicator_of_mem ((he r hr.1).mpr hzero)] at h
    exact one_ne_zero h
  left
  have hall (r) (hr : r ∈ O ∩ Ioi c) : deriv x r = 0 := by
    apply (he r hr.1).mp
    by_contra hn
    have h := hi r hr
    rw [hit,indicator_of_notMem hn] at h
    exact zero_ne_one h
  obtain ⟨r,hr,hr'⟩ := Clock.later (open_end C hz) hc
  exact Subset.antisymm (image_subset_iff.mpr hall)
    (singleton_subset_iff.mpr ⟨r,⟨hr,hr'⟩,hall _ ⟨hr,hr'⟩⟩)

#print axioms decide_velocity


/-- Corollary 8.7 (nri:unit-tangent), exclusivity. Any second tail
meets the open tail of stationarity and hence has a zero velocity. -/
theorem exclusive (hz : z ∈ C.Z) {a b : ℝ} (ha : a ∈ O) (hb : b ∈ O)
    (hs : (x '' (O ∩ Ioi a)).ncard = 1) : 0 ∈ deriv x '' (O ∩ Ioi b) := by
  obtain ⟨q,hq⟩ := ncard_eq_one.mp hs
  obtain ⟨t,ht,hta,htb⟩ := later (open_end C hz) ha hb
  have hv : HasDerivAt x 0 t := by
    apply (hasDerivAt_const t q).congr_of_eventuallyEq
    filter_upwards [((open_end C hz).inter isOpen_Ioi).mem_nhds
      (show t ∈ O ∩ Ioi a from ⟨ht,hta⟩)] with r hr
    exact show x r ∈ ({q} : Set (Point C.n)) from hq ▸ mem_image_of_mem x hr
  exact ⟨t,⟨ht,htb⟩,hv.deriv⟩

#print axioms exclusive

/-- Corollary 8.7 (nri:unit-tangent), stationary branch of
eq:obs-tangent-alternative. Use the mean value theorem on the convex
tail and choose a unit vector in the positive-dimensional ambient space. -/
theorem stationary (hz : z ∈ C.Z) {c : ℝ} (hc : c ∈ O) (hr : ContDiffOn ℝ 1 x O)
    (hzero : deriv x '' (O ∩ Ioi c) = {0}) :
    ∃ a ∈ O ∩ Ioi c, ∃ e : Point C.n, ‖e‖ = 1 ∧ (x '' (O ∩ Ioi a)).ncard = 1 := by
  have ho := open_end C hz
  have hd : EqOn (deriv x) 0 (O ∩ Ioi c) := fun _ ht ↦
    show deriv x _ ∈ ({0} : Set (Point C.n)) from hzero ▸ mem_image_of_mem _ ht
  obtain ⟨a,ha,ha'⟩ := Clock.later ho hc
  obtain ⟨b,hb,hb'⟩ := Clock.later ho ha
  let i : Fin C.n := ⟨0,C.n.pos⟩
  refine ⟨a,⟨ha,ha'⟩,EuclideanSpace.single i 1,by simp,ncard_eq_one.mpr ⟨x b,?_⟩⟩
  refine Subset.antisymm ?_ (singleton_subset_iff.mpr ⟨b,⟨hb,hb'⟩,rfl⟩)
  rintro _ ⟨r,⟨h,h'⟩,rfl⟩
  exact (ho.inter isOpen_Ioi).is_const_of_deriv_eq_zero
    ((C.oriented_convex hz).inter (convex_Ioi _)).isPreconnected
    ((hr.differentiableOn one_ne_zero).mono inter_subset_left) hd
    ⟨h,ha'.trans h'⟩ ⟨hb,ha'.trans hb'⟩

#print axioms stationary

end DefinableGradient.Observations.Tangent
