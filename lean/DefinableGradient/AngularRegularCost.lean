module

public import DefinableGradient.AngularParameters
public import DefinableGradient.AngularCostLimit
public import DefinableGradient.FiberCoordinatesDeriv

/-! # The lower bound for the derivative of the limiting unit direction -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped RealInnerProductSpace
namespace DefinableGradient.Barrier
open Formula OMinimal

/-- Lemma 2.56 (nri:s2:angular). Removing the complement of the interior
of H and then a small subset of its interior loses less than one dimension. -/
theorem angular_small_complement {H V : Set (Point 1)}
    (hd : dimension (interior H \ V) < 1) : dimension (H \ V) < 1 := by
  have h := Boundary.small_interior (interior H \ V) (by simpa using hd)
  have he : interior (H \ V) = ∅ := by
    apply subset_empty_iff.mp
    rw [← h]
    apply isOpen_interior.subset_interior_iff.mpr
    intro x hx
    exact ⟨interior_mono (sdiff_subset : H \ V ⊆ H) hx,(interior_subset hx).2⟩
  simpa using Boundary.small_of_interior (H \ V) he

/-- Lemma 2.56 (nri:s2:angular), nri:s2:tangent through nri:s2:angular-cost.
An open neighborhood of each selected point supplies the level and unit
identities along the horizontal slice where the derivatives are taken. -/
theorem angular_regular_cost {k : ℕ+} {R A : ℝ} {G : Point k → ℝ}
    (hG : ContDiffOn ℝ 1 G (Metric.ball 0 R)) {O : Set (Point (1 + 1))}
    (hO : IsOpen O) {v : Point (1 + 1) → Point k} (hv : ContDiffOn ℝ 1 v O)
    (hY : ∀ z ∈ O, v z ∈ violations R A G z) (x : Point 1) {width : ℝ}
    (hw : 0 < width) (hstrip : ∀ r ∈ Ioo 0 width, concatenate x (singletonCoord r) ∈ O)
    {d : Point k} (hl : Tendsto (fun r ↦ deriv
      (fun t ↦ v (concatenate (singletonCoord t) (singletonCoord r))) (x 0)) (𝓝[>] 0) (𝓝 d)) :
    1 ≤ x 0 * Real.sqrt A * ‖d‖ := by
  obtain ⟨r₀,hr₀⟩ := nonempty_Ioo.mpr hw
  have hx : singletonCoord (x 0) = x := by ext i; rw [Fin.fin_one_eq_zero i]; rfl
  have ha : 0 < x 0 := by
    simpa only [fstCoord_concat] using (hY _ (hstrip r₀ hr₀)).1.1
  refine angular_lower_bound (G := G) ha
    (fun t r ↦ v (concatenate (singletonCoord t) (singletonCoord r)))
    d ?_ hl
  filter_upwards [Ioo_mem_nhdsGT hw] with r hr
  let c (t : ℝ) := concatenate (singletonCoord t) (singletonCoord r)
  have hc : ContDiff ℝ 1 c := (Unary.horizontal_smooth r).comp
    (show ContDiff ℝ 1 singletonCoord from contDiff_euclidean.mpr fun _ ↦ contDiff_id)
  have hmem : c (x 0) ∈ O := by simpa only [c,hx] using hstrip r hr
  have he (t) (ht : c t ∈ O) :
      t ∈ Ioo 0 1 ∧ r ∈ Ioo 0 R ∧ ‖v (c t)‖ = 1 ∧ G (r • v (c t)) = -r ^ 2 / t ∧
        ‖gradient G (r • v (c t)) - ⟪v (c t),gradient G (r • v (c t))⟫ • v (c t)‖ <
          r * Real.sqrt A * t⁻¹ := by
    simpa only [violations,mem_ofPred_eq,c,fstCoord_concat,last_concat,singletonCoord,
      WithLp.ofLp_toLp] using hY (c t) ht
  obtain ⟨_,hrR,hunit,_,hslope⟩ := he _ hmem
  have hB : r • v (c (x 0)) ∈ Metric.ball 0 R := by
    rw [Metric.mem_ball,dist_zero_right,norm_smul,Real.norm_of_nonneg hr.1.le,hunit,mul_one]
    exact hrR.2
  refine ⟨((hv.contDiffAt (hO.mem_nhds hmem)).differentiableAt one_ne_zero).comp _
    (hc.differentiable one_ne_zero).differentiableAt,
    (hG.contDiffAt (Metric.isOpen_ball.mem_nhds hB)).differentiableAt one_ne_zero,?_,hslope⟩
  filter_upwards [hc.continuous.continuousAt (hO.mem_nhds hmem)] with t ht
  exact ⟨(he t ht).2.2.1,(he t ht).2.2.2.1⟩

#print axioms angular_small_complement
#print axioms angular_regular_cost
end DefinableGradient.Barrier
