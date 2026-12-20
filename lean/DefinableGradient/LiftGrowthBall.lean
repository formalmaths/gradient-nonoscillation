module

public import DefinableGradient.LiftGrowthSlope

/-! # No single large-entry set contains a width ball -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Lift.Sample
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open WithLp InnerProductSpace
variable (C : DataLift) {b c : Point C.m} {y z v : Point (C.m + 1)}
    {Y : Mat (C.m + 1)} {i : Fin C.q}
    {U S : Set (Point C.m)}
    {E : Point C.m → Mat (C.m + 1)} {l : Fin C.m} {i' j : Fin (C.m + 1)}
    {i₀ : Fin (C.m + 1)} {s : Bool} {t : ℝ}

/-- Lemma 4.11 (nri:pk:lift, after eq:lift-growth). No unit width
ball from S is contained in one of the sets 𝓑ν. -/
theorem no_ball (hU : U ∈ C.family) (ho : IsOpen U) (hc : ContDiffOn ℝ 1 E U)
    (ht : ∀ x ∈ U, (E x).IsUpperTriangular ∧ ∀ i, 0 < E x i i)
    (hcomp : ∀ x ∈ U, ∀ v, (2 * Real.sqrt (C.m + 1 : ℝ))⁻¹ * gauge C x v ≤
      ‖toEuclideanLin (E x) v‖ ∧
      ‖toEuclideanLin (E x) v‖ ≤ Real.sqrt (C.m + 1 : ℝ) * gauge C x v)
    (hb : b ∈ U) (hball : ∀ c ∈ Metric.closedBall b (C.a b),
      c ∈ U ∧ (C.a b)⁻¹ * C.a c ∈ Icc (1 / 2 : ℝ) 2) (ν : Index C) :
    ¬ Metric.closedBall b (C.a b) ⊆ large C U E ν := by
  rintro hbad
  obtain ⟨l,⟨⟨i,j⟩,hij⟩,s⟩ := ν
  let f := fun t ↦ transition C E b (segment C b l t) i j
  have hu (x) (hx : x ∈ U) := isUnit_iff_ne_zero.mpr
    (Cholesky.det_positive (ht x hx).1 (ht x hx).2).ne'
  have hall (t) (ht' : t ∈ Icc (0 : ℝ) 1) :
      DifferentiableAt ℝ f t ∧ 2 * mu C < polarity s * deriv f t ∧ |f t| ≤ mu C := by
    let c := segment C b l t
    have hd : c ∈ Metric.closedBall b (C.a b) := segment_in C (hU.1 hb) _ ht'
    obtain ⟨hcu,hr⟩ := hball c hd
    have hcmp := transition_pair C (hU.1 hb) (hU.1 hcu) hd hr (hu b hb) (hu c hcu)
      (fun x hx ↦ hcomp x (by
        rcases hx with rfl|hx
        · exact hb
        rwa [mem_singleton_iff.mp hx]))
    obtain ⟨hn,hi⟩ := max_le_iff.mp hcmp
    obtain ⟨htT,hdT⟩ := transition_triangle C (ht b hb).1 (ht b hb).2
      (ht c hcu).1 (ht c hcu).2 hi
    have hΔ := delta_triangle C ho hc (fun x h ↦ (ht x h).1) hcu (ht c hcu).2 l
    have he := entry_deriv C E b l (t := t) rfl (C.width.2.1 _ (hU.1 hcu)) (hu c hcu)
      ((hc.contDiffAt (ho.mem_nhds hcu)).differentiableAt one_ne_zero) hΔ htT i j
    have hg := growth C (hij := hij) (hbad hd) (hU.1 hb) (hU.1 hcu) hr hn (hdT j)
    refine ⟨he.differentiableAt,?_,(Matrix.norm_apply_le_l2_opNorm _ i j).trans hn⟩
    unfold f
    rw [he.deriv]
    exact hg.1.trans_le hg.2
  exact no_growth C (s := s) (f := f) (fun t h ↦ (hall t h).1)
    (fun t h ↦ (hall t h).2.1) (fun t h ↦ (hall t h).2.2)

#print axioms no_ball

end DefinableGradient.Lift.Sample
