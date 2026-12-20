module

public import DefinableGradient.CapHessOriginal

/-! # The closed energy coordinate and the maximum row ratio -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Bands.Separation
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open Polar
variable (D : HessianData) {y : Point (D.C.m + 1)} {s r lam a b : ℝ}
  {z : Fin 2 → Point D.C.k} {p : ℝ × ℝ}

/-- Lemma 5.19 (nri:separator). The closed energy coordinate Υ, extended
by the two prescribed traces at the ends of the label interval. -/
def upsilon (y : Point (D.C.m + 1)) (s : ℝ) :=
  if s ∈ Ioo 0 D.radius then D.F (y,s) else D.E s y

/-- Lemma 5.19 (nri:separator, eq:cap-joint). Continuity at both endpoints
uses the joint limits with fixed base. Apply the mean value theorem in
the open interval to get strict increase on the closed interval. -/
theorem energy_coordinate (hy : y ∈ D.B) :
    ContinuousOn (upsilon D y) (Icc 0 D.radius) ∧ StrictMonoOn (upsilon D y) (Icc 0 D.radius) := by
  have ho := (Square.domain D.toComparisonData hy).1
  have he : EqOn (upsilon D y) (fun s ↦ D.F (y,s)) (Ioo 0 D.radius) :=
    fun _ hs ↦ ite_eq_left hs
  have hc : ContinuousOn (upsilon D y) (Icc 0 D.radius) := by
    intro s hs
    rw [← insert_right_Ico D.size.1.le, ← insert_left_Ioo D.size.1,
      continuousWithinAt_insert,continuousWithinAt_insert]
    by_cases hi : s ∈ Ioo 0 D.radius
    · exact (D.regular.1.continuousOn.comp
        (continuous_const.prodMk continuous_id).continuousOn (fun _ h ↦ ⟨ho,h⟩)).congr he s hi
    have hend : s ∈ ({0,D.radius} : Set ℝ) := by
      simp only [mem_insert_iff,mem_singleton_iff]
      exact or_iff_not_imp_left.mpr fun hn ↦ hs.2.eq_or_lt.resolve_right
        fun ht ↦ hi ⟨lt_of_le_of_ne hs.1 (Ne.symm hn),ht⟩
    have ht : Tendsto (fun v ↦ (y,v)) (𝓝[Ioo 0 D.radius] s)
        (𝓝[D.O ×ˢ Ioo 0 D.radius] (y,s)) :=
      tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.prodMk_nhds nhdsWithin_le_nhds,
        eventually_mem_nhdsWithin.mono fun _ hv ↦ ⟨ho,hv⟩⟩
    rw [ContinuousWithinAt,show upsilon D y s = D.E s y from ite_eq_right hi]
    exact (((D.limits y ho s hend).1.comp ht).fst_nhds).congr'
      (eventually_mem_nhdsWithin.mono fun v hv ↦ (he hv).symm)
  refine ⟨hc,strictMonoOn_of_deriv_pos (convex_Icc _ _) hc ?_⟩
  intro s hs
  rw [interior_Icc] at hs
  rw [(he.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hs)).deriv_eq]
  exact (D.derivatives y ho s hs).2.1

/-- Lemma 5.19 (nri:separator, eq:cap-row). The C² regularity of F gives
continuous partial derivatives. The denominator is positive, and the
maximum is over a finite nonempty set of rows. -/
theorem ratio_continuous (hy : y ∈ D.B) : ContinuousOn (D.ratio y) (Ioo 0 D.radius) := by
  have ho := (Square.domain D.toComparisonData hy).1
  have hop := D.base.2.1.prod (isOpen_Ioo (a := (0 : ℝ)) (b := D.radius))
  have hc : ContinuousOn (fun s ↦ fderiv ℝ D.F (y,s)) (Ioo 0 D.radius) :=
    (D.regular.1.continuousOn_fderiv_of_isOpen hop (by norm_num)).comp
      (continuous_const.prodMk continuous_id).continuousOn (fun _ h ↦ ⟨ho,h⟩)
  have hd (s : ℝ) (hs : s ∈ Ioo 0 D.radius) :=
    (D.regular.1.contDiffAt (hop.mem_nhds (show (y,s) ∈ _ from ⟨ho,hs⟩))).differentiableAt
      (by norm_num)
  have hg : ContinuousOn (fun s ↦ gradient (fun x ↦ D.F (x,s)) y) (Ioo 0 D.radius) := by
    apply ((InnerProductSpace.toDual ℝ (Point (D.C.m + 1))).symm.continuous.comp_continuousOn
      (hc.clm_comp (continuousOn_const (c := ContinuousLinearMap.inl ℝ
        (Point (D.C.m + 1)) ℝ)))).congr
    intro s hs
    apply congrArg (InnerProductSpace.toDual ℝ (Point (D.C.m + 1))).symm
    apply ContinuousLinearMap.ext
    intro v
    exact (Levels.EnergyBands.at_fixed (hd s hs) v).symm
  have hv : ContinuousOn (fun s ↦ deriv (fun t ↦ D.F (y,t)) s) (Ioo 0 D.radius) :=
    (hc.clm_apply (continuousOn_const (c := (0,1)))).congr
      fun s hs ↦ (Levels.EnergyBands.vertical (hd s hs)).symm
  have hφ (j : Fin (D.C.m + 1)) : ContinuousOn (D.φ j y) (Ioo 0 D.radius) := by
    have ht := (toEuclideanLin (D.L.gbar y)⁻¹).continuous_of_finiteDimensional.comp_continuousOn hg
    have hr := (toEuclideanLin (D.R y)).continuous_of_finiteDimensional.comp_continuousOn ht
    have hj := (EuclideanSpace.proj j : Point (D.C.m + 1) →L[ℝ] ℝ).continuous.comp_continuousOn hr
    exact (continuousOn_const.mul hj).div hv fun s hs ↦ (D.derivatives y ho s hs).2.1.ne'
  apply (ContinuousOn.finset_sup'_apply (f := fun j s ↦ |D.φ j y s|)
    Finset.univ_nonempty (fun i _ ↦ (hφ i).abs)).congr
  intro s _
  exact (Finset.sup'_univ_eq_ciSup (fun i ↦ |D.φ i y s|)).symm

#print axioms upsilon
#print axioms energy_coordinate
#print axioms ratio_continuous

end DefinableGradient.Bands.Separation
